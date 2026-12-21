"""Explicit one-hop sibling imports. Never execute an imported module in the checker."""

import ast
from dataclasses import dataclass
from pathlib import Path

from .optional_imports import parse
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
    # Only unconditional imports can be siblings. The guard parser rejects
    # relative imports in either arm before any verified exports are linked.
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
                sibling.read_bytes().decode("utf-8"),
            )
        )
    return tuple(result)


def link(tree: ast.Module, deps: tuple[Dependency, ...], *, check_tools=True):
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
    types = []
    sources = {
        a.name: s.module
        for s in local
        if isinstance(s, ast.ImportFrom)
        for a in s.names
    }
    extra = []
    for d in deps:
        other = parse(d.source)
        if check_tools and (lint(d.source, other) or check_types(d.source, other)):
            raise ValueError(f"failed Ruff or ty in sibling {d.module}")
        ir = {f.name: f for f in lower(other)}
        functions = {f.name: f for f in other.body if isinstance(f, ast.FunctionDef)}
        classes = {s.name: s for s in other.body if isinstance(s, ast.ClassDef)}
        # Carry only explicitly imported schemas and the names used by their definitions.
        selected = [cls for k, cls in classes.items() if k in d.names]
        used = {
            x.id for cls in selected for x in ast.walk(cls) if isinstance(x, ast.Name)
        }
        if (used & classes.keys()) - set(d.names):
            raise ValueError("import the referenced sibling record types explicitly")
        for s in other.body:
            if not isinstance(s, ast.ImportFrom):
                continue
            for a in s.names:
                if a.name not in used:
                    continue
                if a.name in sources and sources[a.name] == s.module:
                    continue
                if a.name in occupied or a.name in exports:
                    raise ValueError(f"shadowed schema import {a.name}")
                occupied.add(a.name)
                sources[a.name] = s.module
                extra.append(ast.copy_location(ast.ImportFrom(s.module, [a], 0), s))
        types.extend(selected)
        for key in d.names:
            if key in classes and key not in occupied and key not in exports:
                occupied.add(key)
                continue
            target = ir.get(key)
            if key in occupied or target is None:
                raise ValueError(f"missing or shadowed sibling function {key}")
            dec = functions[key].decorator_list
            if (
                not dec
                or not isinstance(dec[0], ast.Name)
                or dec[0].id != "verified"
                or not target.direct_wp
            ):
                raise ValueError(f"{key} must be a verified direct WP helper")
            needed = {key}
            for k, f in reversed(ir.items()):
                if k in needed:
                    needed.update(f.callees)
            for k, f in ir.items():
                if k in needed:
                    if k in occupied or (k in exports and exports[k] is not f):
                        raise ValueError(f"shadowed sibling dependency {k}")
                    exports[k] = f
    pos = next(
        (i for i, s in enumerate(local) if not isinstance(s, ast.ImportFrom)),
        len(local),
    )
    local[pos:pos] = [*extra, *types]
    return ast.Module(body=local, type_ignores=tree.type_ignores), exports
