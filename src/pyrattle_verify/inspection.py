"""Read-only CLI checks for the active toolchain and saved proof artifacts."""

import hashlib
import platform
import subprocess
from importlib import import_module
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path
from typing import Any

from .backend import CHECKER, prove, replay
from .config import local_policy
from .native import engine

_PROBE = """from native.Int use ℤ, ring_laws, 𝟘, ◌+◌
from std.Path use ◌≡◌

goal0 : (x : ℤ) → x + 𝟘 ≡ x
goal0 x = simp ring_laws
"""


def _version(package: str) -> str | None:
    try:
        return version(package)
    except PackageNotFoundError:
        return None


def _binary_version(name: str) -> str | None:
    # Resolve binaries exactly as the check command does, independent of PATH.
    try:
        binary = getattr(import_module(name), f"find_{name}_bin")()
        result = subprocess.run(
            [binary, "--version"], check=True, capture_output=True, text=True, timeout=5
        )
        return result.stdout.strip().removeprefix(name + " ") or None
    except (AttributeError, ImportError, OSError, subprocess.SubprocessError):
        return None


def environment() -> dict[str, Any]:
    ty, ruff = _binary_version("ty"), _binary_version("ruff")
    native: dict[str, Any] = {"available": False, "lib": None}
    try:
        bridge, lib = engine()
        native.update(
            binding=bridge.__file__, lib=str(lib), version=_version("pyrattle-antt")
        )
        probe = prove(_PROBE, 1)
        if probe["status"] == "proven":
            native["available"] = True
        else:
            native["reason"] = probe["reason"]
    except (ImportError, AttributeError, OSError) as exc:
        native["reason"] = str(exc)

    try:
        root, config = local_policy(Path.cwd() / "pyproject.toml")
        path = root / ".pyrattle_cache"
        cache = {
            "path": str(path),
            "exists": path.is_dir(),
            "enabled": config.get("cache", False),
        }
    except (OSError, TypeError, ValueError) as exc:
        cache = {"reason": str(exc)}
    ready = bool(ty and ruff and native["available"])
    return {
        "status": "ready" if ready else "incomplete",
        "ready_for_verify": ready,
        "python": platform.python_version(),
        "platform": platform.system(),
        "architecture": platform.machine(),
        "antt": native,
        "ty": ty,
        "ruff": ruff,
        "pydantic": _version("pydantic"),
        "z3": _version("z3-solver"),
        "cache": cache,
    }


def show_environment(report: dict[str, Any]) -> None:
    print(f"Verification stack {report['status'].upper()}")
    print(
        f"  Python {report['python']} on {report['platform']} {report['architecture']}"
    )
    native = report["antt"]
    if native["available"]:
        print(f"  AnTT kernel probe passed ({native['binding']})")
    else:
        print(f"  AnTT unavailable ({native['reason']})")
        print("  Install pyrattle-antt or run ./scripts/setup-antt.sh in the checkout.")
    if native["lib"]:
        print(f"  Library {native['lib']}")
    for name in ("ty", "ruff", "pydantic", "z3"):
        optional = " (optional)" if name in {"pydantic", "z3"} else ""
        print(f"  {name}{optional}  {report[name] or 'unavailable'}")
    cache = report["cache"]
    if "reason" in cache:
        print(f"  Cache configuration error  {cache['reason']}")
    else:
        policy = "enabled" if cache["enabled"] else "disabled"
        state = "present" if cache["exists"] else "absent"
        print(f"  Cache {policy}  {cache['path']} ({state})")


def artifact(
    path: Path | None,
    manifest: Path | None = None,
    source: Path | None = None,
    *,
    regenerate: bool = False,
) -> dict[str, Any]:
    report: dict[str, Any] = {
        "status": "unknown",
        "sha256": None,
        "checker": CHECKER,
        "declarations": None,
        "holes": None,
        "axioms": None,
        "kernel_checked": False,
        "cached": False,
    }
    try:
        receipt = None
        source_path: Path | None = None
        if manifest is not None:
            from .receipts import locate, read

            receipt, checked = read(manifest, source)
            report["source_checked"] = checked
            report["source_bytes_checked"] = checked
            report["statement_checked"] = False
            source_path = source or locate(manifest, receipt["source"])
            path = path or locate(manifest, receipt["artifact"])
        if path is None:
            raise ValueError("Missing certificate")
        data = path.read_bytes()
        report["sha256"] = hashlib.sha256(data).hexdigest()
        if receipt and report["sha256"] != receipt["artifact_sha256"]:
            raise ValueError("Artifact SHA-256 mismatch")
        if regenerate:
            if receipt is None or source_path is None or not source_path.exists():
                raise ValueError(
                    "--regenerate requires --manifest and an existing source file"
                )
            from tempfile import TemporaryDirectory

            from .cli import check

            with TemporaryDirectory(prefix="pyrattle-regen-") as folder:
                re_emitted = Path(folder) / "regen.antt"
                regen = check(
                    source_path,
                    "off",
                    re_emitted,
                    cache=False,
                    wp_only=(receipt["mode"] == "wp"),
                    require_ir=True,
                )
                if regen["status"] != "proven" or not re_emitted.exists():
                    raise ValueError(
                        "Regenerating certificate from source failed: "
                        + str(regen.get("reason", regen["status"]))
                    )
                if re_emitted.read_bytes() != data:
                    raise ValueError(
                        "Regenerated certificate does not match artifact (statement mismatch)"
                    )
            report["statement_checked"] = True
        result = replay(data.decode("utf-8"))
        if (
            receipt
            and result["status"] == "proven"
            and result["declarations"] != receipt["declarations"]
        ):
            raise ValueError("Declaration count mismatch")
        report.update(result)
    except (OSError, ValueError, SyntaxError, RecursionError) as exc:
        report["reason"] = str(exc)
    return report
