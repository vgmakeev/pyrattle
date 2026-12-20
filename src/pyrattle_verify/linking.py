"""Explicit one-hop sibling imports. Never execute an imported module in the checker."""

import ast
from dataclasses import dataclass
from pathlib import Path

from .schemas import reject


@dataclass(frozen=True)
class Dependency:
    module: str
    names: tuple[str, ...]
    source: str


def dependencies(path: Path, source: str) -> tuple[Dependency, ...]:
    if "import" not in source:
        return ()
    result = []
    for stmt in ast.parse(source).body:
        if not isinstance(stmt, ast.ImportFrom) or not stmt.level:
            continue
        key = stmt.module
        if (
            stmt.level != 1
            or key is None
            or not key.isidentifier()
            or key in {"__init__", "checked"}
            or any(a.asname or not a.name.isidentifier() for a in stmt.names)
        ):
            reject(stmt, "expected a named relative import from a sibling")
        sibling = path.with_name(key + ".py")
        if sibling.is_symlink() or not sibling.is_file() or sibling.samefile(path):
            reject(stmt, "expected a distinct sibling source file")
        result.append(
            Dependency(
                key,
                tuple(a.name for a in stmt.names),
                sibling.read_text(encoding="utf-8"),
            )
        )
    return tuple(result)


def link(tree: ast.Module, deps: tuple[Dependency, ...]):
    """Return local AST and verified IR exports to re-prove in the caller."""
    from .frontend import lower
    from .shield import lint
    from .typecheck import check_types

    local = []
    imports = []
    occupied = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom) and stmt.level:
            if stmt.level != 1 or any(a.asname for a in stmt.names):
                reject(stmt, "unsupported linked import")
            imports.append((stmt.module, tuple(a.name for a in stmt.names)))
            continue
        if isinstance(stmt, ast.ImportFrom):
            occupied.update(a.name for a in stmt.names)
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            occupied.add(stmt.name)
        local.append(stmt)
    if imports != [(d.module, d.names) for d in deps]:
        raise ValueError("relative imports require an explicit sibling source")
    exports = {}
    for d in deps:
        other = ast.parse(d.source)
        if lint(d.source, other) or check_types(d.source, other):
            raise ValueError(f"failed Ruff or ty in sibling {d.module}")
        ir = {f.name: f for f in lower(other)}
        functions = {f.name: f for f in other.body if isinstance(f, ast.FunctionDef)}
        for key in d.names:
            target = ir.get(key)
            if key in occupied or key in exports or target is None:
                raise ValueError(f"missing or shadowed sibling function {key}")
            dec = functions[key].decorator_list
            if (
                not dec
                or not isinstance(dec[0], ast.Name)
                or dec[0].id != "verified"
                or target.callees
                or not (target.info.refined or target.info.disjoint)
                or target.info.division
            ):
                raise ValueError(
                    f"{key} must be a verified leaf with a refined or disjoint contract"
                )
            exports[key] = target
    return ast.Module(body=local, type_ignores=tree.type_ignores), exports
