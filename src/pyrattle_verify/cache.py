"""Opt-in local reuse of successful reports. Proof generation always bypasses it."""

import hashlib
import json
import sys
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path
from tempfile import TemporaryDirectory

from .native import engine


def fingerprint():
    bridge, lib = engine()
    if bridge.__file__ is None:
        raise ImportError("No native module location")
    package = Path(__file__).parent
    versions = {}
    for name in (
        "pyrattle-verify",
        "pyrattle-antt",
        "ty",
        "ruff",
        "pydantic",
        "z3-solver",
    ):
        try:
            versions[name] = version(name)
        except PackageNotFoundError:
            versions[name] = None
    digest = hashlib.sha256()
    for root, pattern in (
        (package, "**/*.py"),
        (lib.parent, "*.so"),
        (lib.parent, "*.pyd"),
        (lib.parent, "*.py"),
        (lib, "**/*.antt"),
    ):
        for file in sorted(root.glob(pattern)):
            digest.update(file.relative_to(root).as_posix().encode())
            with file.open("rb") as stream:
                digest.update(hashlib.file_digest(stream, "sha256").digest())
    return [sys.version, versions, digest.hexdigest()]


class ReportCache:
    """Share a toolchain snapshot only within one CLI invocation."""

    def __init__(self, root: Path):
        self.root = root / ".pyrattle_cache"
        self.tools = fingerprint()

    def entry(self, source, siblings, flags):
        # Path.read_text normalizes line endings. Preserve comments, positions
        # and whitespace because diagnostics and suppression checks depend on them.
        deps = [(d.module, d.names, d.source) for d in siblings]
        blob = json.dumps([self.tools, source, deps, flags], sort_keys=True).encode()
        return self.root / (hashlib.sha256(blob).hexdigest() + ".json")


def open_cache(root):
    try:
        return ReportCache(root)
    except (OSError, ImportError):
        return None


def read(entry: Path):
    try:
        data = json.loads(entry.read_text(encoding="utf-8"))
        if isinstance(data, dict) and data.get("key") == entry.stem:
            report = data.get("report")
            if (
                isinstance(report, dict)
                and report.get("status") == "proven"
                and "wp_checked" in report
            ):
                return {**report, "cached": True}
    except (OSError, ValueError, RecursionError):
        pass
    return None


def write(entry: Path, report):
    if report["status"] != "proven":
        return
    try:
        entry.parent.mkdir(exist_ok=True)
        with TemporaryDirectory(dir=entry.parent) as temp:
            tmp = Path(temp) / "report"
            tmp.write_text(
                json.dumps({"key": entry.stem, "report": report}), encoding="utf-8"
            )
            tmp.replace(entry)
    except OSError:
        pass  # A read-only checkout or a concurrent cleanup cannot change a verdict.
