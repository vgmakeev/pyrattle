import argparse
import ast
import json
import subprocess
from collections import Counter
from pathlib import Path
from typing import Any

from . import cache as reports_cache
from .backend import check_source
from .config import configuration, local_policy
from .linking import dependencies
from .shield import diagnose

_MARKERS = {"verified", "requires", "ensures", "validate_call"}
_IGNORE = {"__pycache__", "node_modules", "venv", "dist", "build"}


def marked(source: str) -> bool:
    """Also select unsupported aliases and nested uses so they get diagnostics."""
    nodes = list(ast.walk(ast.parse(source)))
    names = set(_MARKERS)
    for node in nodes:
        if isinstance(node, ast.ImportFrom) and node.module in {
            "pyrattle_verify",
            "pydantic",
        }:
            names.update(a.asname or a.name for a in node.names if a.name in _MARKERS)
    for node in nodes:
        if (
            isinstance(node, ast.Subscript)
            and isinstance(node.value, ast.Name)
            and node.value.id == "Annotated"
        ):
            return True
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            for decorator in node.decorator_list:
                expr = decorator.func if isinstance(decorator, ast.Call) else decorator
                if isinstance(expr, ast.Name) and expr.id in names:
                    return True
                if isinstance(expr, ast.Attribute) and expr.attr in _MARKERS:
                    return True
    return False


def check(
    path: Path,
    mode: str,
    emit: Path | None = None,
    *,
    discover=False,
    wp_only=False,
    require_ir=True,
    audit_limit=None,
    cache=None,
    manifest=None,
):
    source = ""
    try:
        source = path.read_bytes().decode("utf-8")
        if manifest is not None and manifest.exists():
            raise FileExistsError("Receipt already exists")
        if discover and not marked(source):
            return None
        if audit_limit is not None:
            from .audit import audit

            return diagnose(
                audit(source, mode, audit_limit, siblings=dependencies(path, source))
            )
        siblings = dependencies(path, source)
        store = None
        if emit is None and cache is not False:
            if isinstance(cache, reports_cache.ReportCache):
                store = cache
            else:
                root, policy = local_policy(path)
                if cache is True or (cache is None and policy.get("cache", False)):
                    store = reports_cache.open_cache(root)
        entry = (
            store.entry(source, siblings, (mode, require_ir, wp_only, discover))
            if store
            else None
        )
        if entry and (hit := reports_cache.read(entry)):
            return hit
        report, _ = check_source(
            source,
            emit,
            z3_mode=mode,
            require_ir=require_ir,
            wp_only=wp_only,
            siblings=siblings,
        )
        report["coverage_required"] = (
            "wp" if wp_only else "whole-function" if require_ir else "paths"
        )
        report["cached"] = False
        if manifest is not None and report["status"] == "proven":
            from .receipts import write

            write(manifest, path, source, siblings, emit, report)
        if entry:
            reports_cache.write(entry, report)
        return report
    except (ValueError, SyntaxError, RecursionError) as e:
        tree = None
        if not isinstance(e, (SyntaxError, RecursionError, UnicodeError)):
            tree = ast.parse(source)
        return diagnose({"status": "unsupported", "reason": str(e)}, tree)
    except (OSError, subprocess.TimeoutExpired) as e:
        return diagnose({"status": "unknown", "reason": str(e)})


def exit_code(report: dict[str, Any]) -> int:
    return {
        "proven": 0,
        "no_findings": 0,
        "weak_spec": 1,
        "unsound": 1,
        "disproven": 1,
        "inconsistent": 1,
    }.get(report["status"], 2)


def settings(root: Path):
    config = configuration(root)
    if config is None:
        return {}, None
    include = config.get("include", ["**/*.py"])
    if not isinstance(include, list) or not include:
        raise ValueError("tool.pyrattle.include needs a nonempty list of patterns")
    selected = set()
    for pattern in include:
        if (
            not isinstance(pattern, str)
            or not pattern
            or Path(pattern).is_absolute()
            or ".." in Path(pattern).parts
        ):
            raise ValueError("Expected a project-relative include glob")
        paths = {
            p
            for p in root.glob(pattern)
            if p.suffix == ".py"
            and p.is_file()
            and not any(
                part.startswith(".") or part in _IGNORE
                for part in p.relative_to(root).parts[:-1]
            )
        }
        if not paths:
            raise ValueError(f"No Python files matched {pattern!r}")
        selected.update(paths)
    return config, selected


def project(
    root: Path,
    mode: str,
    *,
    require_ir=True,
    audit_limit=None,
    wp_only=False,
    cache=None,
) -> tuple[dict[str, Any], int]:
    reports: list[dict[str, Any]] = []
    try:
        config, selected = settings(root)
    except (ValueError, TypeError, OSError, NotImplementedError) as exc:
        return diagnose(
            {
                "status": "incomplete",
                "reports": [],
                "unmarked": [],
                "excluded": [],
                "kind": "configuration",
                "reason": str(exc),
            }
        ), 2
    strict = config.get("strict", selected is not None)
    wp_only = wp_only or (
        config.get("wp_only", False) and audit_limit is None and require_ir
    )
    use_cache = cache if cache is not None else config.get("cache", False)
    store = (
        reports_cache.open_cache(root) if use_cache and audit_limit is None else None
    )
    unmarked = []
    excluded = []
    # Only visit ancestors of selected files. Unrelated trees can contain
    # thousands of excluded paths and must not pollute project diagnostics.
    ancestors = None if selected is None else {d for p in selected for d in p.parents}

    def on_error(error: OSError):
        reports.append(
            {"path": error.filename, "status": "unknown", "reason": str(error)}
        )

    for folder, dirs, files in root.walk(on_error=on_error):
        for name in sorted(dirs):
            if ancestors is not None and folder / name not in ancestors:
                dirs.remove(name)
            elif name.startswith(".") or name in _IGNORE:
                excluded.append(str((folder / name).relative_to(root)))
                dirs.remove(name)
        dirs.sort()
        for name in sorted(files):
            path = folder / name
            relative = str(path.relative_to(root))
            if selected is not None and path not in selected:
                continue
            if path.is_symlink():
                excluded.append(relative)
                continue
            if path.suffix != ".py":
                continue
            if selected is not None:
                selected.remove(path)
            report = check(
                path,
                mode,
                discover=not strict,
                wp_only=wp_only,
                require_ir=require_ir,
                audit_limit=audit_limit,
                cache=store or False,
            )
            if report is None:
                unmarked.append(relative)
            else:
                reports.append({"path": relative, **report})
    if selected:
        for missing in sorted(selected):
            reports.append(
                {
                    "status": "unsupported",
                    "path": str(missing.relative_to(root)),
                    "reason": "Configured file was excluded or unavailable",
                }
            )
    code = max(map(exit_code, reports), default=2)
    status = ("proven", "failed", "incomplete")[code]
    if audit_limit is not None:
        statuses = {r["status"] for r in reports}
        status = next(
            (
                s
                for s in ("unsound", "disproven", "inconsistent", "weak_spec")
                if s in statuses
            ),
            "incomplete" if code else "no_findings",
        )
        code = exit_code({"status": status})
    result: dict[str, Any] = {
        "status": status,
        "reports": reports,
        "unmarked": unmarked,
        "excluded": excluded,
    }
    if audit_limit is not None:
        counts = Counter()
        for report in reports:
            counts.update(report.get("counts", {}))
        result["counts"] = dict(counts)
        result["incomplete_reasons"] = (
            sorted(
                {
                    reason
                    for report in reports
                    for reason in report.get("incomplete_reasons", ["baseline"])
                }
            )
            if reports
            else ["no_modules"]
        )
        result["truncated"] = any(
            f["truncated"] for report in reports for f in report.get("functions", [])
        )
    if not reports:
        result["reason"] = "No Python modules with contract decorators found"
    if audit_limit is None:
        result.update(
            wp_only=wp_only,
            modules=len(reports),
            cached=bool(reports) and all(r.get("cached", False) for r in reports),
            ir_checked=[
                f"{r['path']}:{name}"
                for r in reports
                for name in r.get("ir_checked", ())
            ],
            wp_checked=[
                f"{r['path']}:{name}"
                for r in reports
                for name in r.get("wp_checked", ())
            ],
            ir_unchecked=[
                f"{r['path']}:{name}"
                for r in reports
                for name in r.get("ir_unchecked", ())
            ],
        )
    return diagnose(result), code


def display(path: Path, report: dict[str, Any]):
    print(path, report["status"].upper())
    if "baseline" in report:
        base = report["baseline"]
        print(
            f"  strict check = {base['status']}, proof control = {report.get('proof_control', 'not run')}"
        )
        if base["status"] != "proven":
            display(path, base)
            return
        for warning in base.get("warnings", ()):
            print(f"  {warning['function']} [{warning['rule']}] {warning['message']}")
        for function in report.get("functions", ()):
            counts = (
                ", ".join(f"{k}={v}" for k, v in function["counts"].items())
                or "no candidates"
            )
            print(
                f"  {function['function']}  {counts}"
                + (" (limit reached)" if function["truncated"] else "")
            )
            if missing := function["inputs_not_in_postconditions"]:
                print("    inputs absent from postconditions: " + ", ".join(missing))
            for row in function["mutations"]:
                if row["status"] == "survived":
                    print(
                        f"    {path}:{row['line']}  {row['kind']} survived: {row['before']}. {row['reason']}"
                    )
                if row["status"] == "weak_spec":
                    print(
                        f"    {path}:{row['line']}  {row['before']} -> {row['after']}"
                    )
                    print(
                        f"      {row['inputs']}  original={row['original']}  mutant={row['mutant']}"
                    )
            if proposal := function.get("suggestion"):
                if proposal["status"] == "proven":
                    if "replace_lines" in proposal:
                        first, last = proposal["replace_lines"]
                        location = f"replace lines {first}-{last}"
                    else:
                        location = (
                            f"insert before line {proposal['insert_before_line']}"
                        )
                    print(
                        f"    Review and {location} "
                        f"(proven, rejects {proposal['covered']}/{proposal['total']} weak mutations)"
                    )
                    for rule in proposal["decorators"]:
                        print(f"      {rule}")
                else:
                    print(f"    No suggestion: {proposal['reason']}")
        for assumption in report.get("assumptions", ()):
            print(f"  trusted: {assumption}")
        return
    has_witness = "antt_witness" in report
    for k, v in report.items():
        if k == "warnings":
            continue  # Included in diagnostics.
        if has_witness and k in {"reason", "antt_witness"}:
            continue  # Summarized concisely inside diagnostics below.
        if k == "diagnostics":
            for d in v:
                if witness := d.get("antt_witness"):
                    fn = d.get("function") or "function"
                    tactic = witness["tactic"]
                    if obligation := witness.get("obligation"):
                        summary = f"{fn} failed obligation `{obligation}` (AnTT {tactic})"
                    else:
                        summary = f"{fn} proof obligation refused by AnTT {tactic}"
                    print(f"  {path}:{d['line']}:{d['column']} [{d['rule']}] {summary}")
                    if values := witness.get("values"):
                        formatted = ", ".join(
                            f"{name} = {val}" for name, val in values.items()
                        )
                        print(f"    antt witness (abstract): {formatted}")
                else:
                    print(
                        f"  {path}:{d['line']}:{d['column']} [{d['rule']}] {d['message']}"
                    )
                if "rejected_match" in d:
                    print(f"    rejected_match = {d['rejected_match']}")
        elif k not in {"status", "path"}:
            print(f"  {k} = {v}")


def _check_options(parser):
    parser.add_argument(
        "file",
        type=Path,
        nargs="?",
        default=Path("."),
        help="Python module or directory (default: current directory)",
    )
    parser.add_argument("--json", action="store_true")
    parser.add_argument(
        "--cache",
        action=argparse.BooleanOptionalAction,
        default=None,
        help="Reuse successful local check reports (default off)",
    )
    parser.add_argument(
        "--manifest", type=Path, help="Write a proof receipt alongside --emit"
    )
    coverage = parser.add_mutually_exclusive_group()
    coverage.add_argument(
        "--require-ir",
        action="store_true",
        default=True,
        help="Require whole-function IR certificates (default)",
    )
    coverage.add_argument(
        "--wp-only",
        action="store_true",
        help="Require direct WP proofs without symbolic path obligations",
    )
    coverage.add_argument(
        "--paths-only",
        action="store_false",
        dest="require_ir",
        help="Allow path-only checks for exploration and emit only path obligations",
    )
    parser.add_argument("--emit", type=Path, help="Save generated AnTT to a new file")
    parser.add_argument(
        "--z3",
        choices=["auto", "on", "off"],
        default="auto",
        help="Use Z3 if installed (auto), require it (on), or skip it (off)",
    )
    parser.add_argument(
        "--max-mutants", type=int, help="Audit limit per function (default 32)"
    )


def main(argv=None):
    parser = argparse.ArgumentParser(prog="pyrattle")
    commands = parser.add_subparsers(dest="command", required=True)
    for name, help_text in (
        ("check", "Verify Python modules"),
        ("audit", "Test contracts against mutations"),
    ):
        _check_options(commands.add_parser(name, help=help_text))
    doctor = commands.add_parser("doctor", help="Inspect the verification environment")
    doctor.add_argument(
        "--strict", action="store_true", help="Fail if AnTT, ty or Ruff is unavailable"
    )
    doctor.add_argument("--json", action="store_true")
    replay = commands.add_parser(
        "replay", help="Recheck a saved AnTT certificate without the cache"
    )
    replay.add_argument("file", type=Path, nargs="?")
    replay.add_argument(
        "--manifest", type=Path, help="Validate a portable proof receipt"
    )
    replay.add_argument(
        "--source", type=Path, help="Require this source and its sibling files to match"
    )
    replay.add_argument(
        "--regenerate",
        action="store_true",
        help="Re-emit the certificate from source and verify statement equality",
    )
    replay.add_argument("--json", action="store_true")
    demo = commands.add_parser(
        "demo", help="Create a checkout example and runtime test"
    )
    demo.add_argument("--out", type=Path, required=True)
    demo.add_argument(
        "--force", action="store_true", help="Replace existing demo files only"
    )
    args = parser.parse_args(argv)
    if args.command == "demo":
        from .demo import create

        try:
            create(args.out, args.force)
        except OSError as exc:
            parser.error(str(exc))
        return 0
    if args.command in {"doctor", "replay"}:
        from .inspection import artifact, environment, show_environment

        if args.command == "doctor":
            report = environment()
            code = 2 if args.strict and not report["ready_for_verify"] else 0
        else:
            if not args.manifest and (not args.file or args.source or args.regenerate):
                parser.error(
                    "replay requires an artifact or --manifest. --source and --regenerate require --manifest"
                )
            report = artifact(
                args.file, args.manifest, args.source, regenerate=args.regenerate
            )
            code = exit_code(report)
        if args.json:
            print(json.dumps({"schema_version": 1, **report}, ensure_ascii=False))
        elif args.command == "doctor":
            show_environment(report)
        else:
            display(args.file or args.manifest, report)
        return code
    if args.manifest and (
        not args.emit
        or not args.require_ir
        or args.command != "check"
        or args.emit == args.manifest
    ):
        parser.error(
            "--manifest requires check with --emit and a distinct receipt path, without --paths-only"
        )
    audit_limit = None
    if args.command == "audit":
        if not args.require_ir or args.emit is not None or args.wp_only:
            parser.error(
                "audit requires strict checks and does not support --wp-only, --paths-only or --emit"
            )
        audit_limit = 32 if args.max_mutants is None else args.max_mutants
        if audit_limit < 1:
            parser.error("--max-mutants must be positive")
    elif args.max_mutants is not None:
        parser.error("--max-mutants requires audit")
    if args.file.is_dir():
        if args.emit is not None:
            parser.error("--emit requires a single Python file")
        report, code = project(
            args.file,
            args.z3,
            cache=args.cache,
            require_ir=args.require_ir,
            audit_limit=audit_limit,
            wp_only=args.wp_only,
        )
        if not args.json:
            for row in report["reports"]:
                display(args.file / row["path"], row)
            print(
                f"{report['status'].upper()}  reports={len(report['reports'])}  unmarked={len(report['unmarked'])}  excluded={len(report['excluded'])}"
            )
            if audit_limit is not None:
                print(
                    "  "
                    + "  ".join(f"{key}={n}" for key, n in report["counts"].items())
                )
            if "reason" in report:
                print(report["reason"])
    else:
        report = check(
            args.file,
            args.z3,
            args.emit,
            manifest=args.manifest,
            cache=args.cache,
            wp_only=args.wp_only,
            require_ir=args.require_ir,
            audit_limit=audit_limit,
        )
        assert report is not None
        code = exit_code(report)
        if not args.json:
            display(args.file, report)
    if audit_limit is None:
        report.setdefault("cached", False)
        for row in report.get("reports", ()):
            row.setdefault("cached", False)
    if args.json:
        print(json.dumps({"schema_version": 1, **report}, ensure_ascii=False))
    return code
