"""Run ty on the exact module and type-check the predicates in their declared domain."""

import ast
import io
import json
import subprocess
import sys
import tokenize
from importlib import import_module
from pathlib import Path
from tempfile import TemporaryDirectory

from .optional_imports import typed_source


def _predicate_checks(tree: ast.Module):
    """Callable[..., bool] alone leaves lambda parameters unknown to a type checker."""
    lines: list[str] = []
    spans: dict[int, tuple[int, int]] = {}
    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom) and stmt.level == 1:
            lines.extend(
                f"from linked.{stmt.module} import {a.name}" for a in stmt.names
            )
        if isinstance(stmt, ast.ImportFrom) and stmt.module in {
            "decimal",
            "datetime",
            "typing",
        }:
            lines.append(ast.unparse(stmt))
        if (
            isinstance(stmt, ast.Assign)
            and isinstance(stmt.value, ast.BinOp)
            and isinstance(stmt.value.op, ast.BitOr)
            and len(stmt.targets) == 1
            and isinstance(stmt.targets[0], ast.Name)
        ):
            lines.append(f"from checked import {stmt.targets[0].id}")
        if isinstance(stmt, ast.ClassDef):
            lines.append(f"from checked import {stmt.name}")
    targets = [(n, None) for n in tree.body if isinstance(n, ast.FunctionDef)]
    for cls in tree.body:
        if isinstance(cls, ast.ClassDef) and any(
            isinstance(b, ast.Name) and b.id == "Protocol" for b in cls.bases
        ):
            targets.extend(
                (m, cls.name) for m in cls.body if isinstance(m, ast.FunctionDef)
            )
    for fn, owner in targets:
        annotations = {a.arg: a.annotation for a in fn.args.args}
        if owner:
            annotations["self"] = ast.Name(id=owner, ctx=ast.Load())
        annotations["result"] = fn.returns
        for d in fn.decorator_list:
            if (
                not isinstance(d, ast.Call)
                or len(d.args) != 1
                or not isinstance(d.args[0], ast.Lambda)
            ):
                continue
            pred = d.args[0]
            typed = []
            for arg in pred.args.args:
                ann = annotations.get(arg.arg)
                if ann is None and arg.arg.startswith("old_"):
                    ann = annotations.get(arg.arg[4:])
                name = "int" if ann is None else ast.unparse(ann)
                if (
                    (
                        isinstance(ann, ast.Subscript)
                        and isinstance(ann.value, ast.Name)
                        and ann.value.id == "Annotated"
                    )
                    and isinstance(ann.slice, ast.Tuple)
                    and ann.slice.elts
                ):
                    name = ast.unparse(ann.slice.elts[0])
                if name == "Optional[int]":
                    name = "int | None"
                if any(
                    isinstance(n, ast.ClassDef) and n.name == name for n in tree.body
                ):
                    name = f"checked.{name}"
                    if "import checked" not in lines:
                        lines.append("import checked")
                typed.append(f"{arg.arg}: {name}")
            args = ", ".join(typed)
            lines.append(f"def predicate{len(lines)}({args}) -> bool:")
            lines.append(f"    return {ast.unparse(pred.body)}")
            spans[len(lines)] = spans[len(lines) - 1] = (
                pred.body.lineno,
                pred.body.col_offset + 1,
            )
    return lines, spans


def check_types(source: str, tree: ast.Module, *, siblings=()):
    try:
        executable = import_module("ty").find_ty_bin()
    except (ImportError, OSError):
        return {
            "status": "unknown",
            "reason": "Missing ty. Install pyrattle-verify[verify].",
        }
    # Keep local ty settings, baselines and suppressions out of the proof boundary.
    for token in tokenize.generate_tokens(io.StringIO(source).readline):
        if token.type == tokenize.COMMENT and token.string.lstrip("# ").startswith(
            "ty:"
        ):
            return {
                "status": "unsupported",
                "reason": f"line {token.start[0]}: ty directives are not allowed in checked modules",
            }
    lines, spans = _predicate_checks(tree)
    with TemporaryDirectory(prefix="pyrattle-types-") as folder:
        root = Path(folder)
        (root / "ty.toml").write_text(
            "[analysis]\nrespect-type-ignore-comments = false\n"
        )
        package = root
        if siblings:
            package = root / "linked"
            package.mkdir()
            (package / "__init__.py").touch()
            for dep in siblings:
                if not dep.module.isidentifier() or dep.module in {
                    "checked",
                    "__init__",
                }:
                    raise ValueError("invalid sibling module name")
                (package / (dep.module + ".py")).write_text(
                    typed_source(dep.source), encoding="utf-8"
                )
            lines = [
                "from linked import checked"
                if line == "import checked"
                else line.replace("from checked import ", "from linked.checked import ")
                for line in lines
            ]
        checked = package / "checked.py"
        checked.write_text(typed_source(source), encoding="utf-8")
        paths = [str(checked.relative_to(root))]
        if lines:
            (root / "predicates.py").write_text(
                "\n".join(lines) + "\n", encoding="utf-8"
            )
            paths.append("predicates.py")
        run = subprocess.run(
            [
                executable,
                "check",
                "--config-file",
                "ty.toml",
                "--error",
                "all",
                "--python",
                sys.executable,
                "--python-version",
                f"{sys.version_info.major}.{sys.version_info.minor}",
                "--extra-search-path",
                str(Path(__file__).resolve().parents[1]),
                "--output-format",
                "sarif",
                *paths,
            ],
            cwd=root,
            check=False,
            capture_output=True,
            encoding="utf-8",
            timeout=30,
        )
    try:
        session = json.loads(run.stdout)["runs"][0]
        if session["tool"]["driver"]["name"] != "ty" or not isinstance(
            session["results"], list
        ):
            raise ValueError
        diagnostics = []
        for result in session["results"]:
            if result["level"] == "note":
                continue
            location = result["locations"][0]["physicalLocation"]
            region = location["region"]
            line, column = region["startLine"], region.get("startColumn", 1)
            predicate = location["artifactLocation"]["uri"].endswith("predicates.py")
            if predicate:
                line, column = spans.get(line, (line, column))
            diagnostics.append(
                {
                    "rule": result["ruleId"],
                    "message": result["message"]["text"],
                    "line": line,
                    "column": column,
                    "contract": predicate,
                }
            )
    except (ValueError, TypeError, KeyError, IndexError):
        return {"status": "unknown", "reason": run.stderr[:500] or "Invalid ty report"}
    if diagnostics:
        return {
            "status": "unsupported",
            "reason": "ty rejected this module",
            "diagnostics": diagnostics,
        }
    if run.returncode:
        return {"status": "unknown", "reason": run.stderr[:500] or "ty did not finish"}
    return None
