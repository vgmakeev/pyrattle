"""Build a single WP artifact with no path declarations or source equalities."""

import ast
from collections.abc import Mapping

from .certificates import _IMPORTS
from .frontend import lower
from .scalar_wp import append
from .symbolic import Function, prepare_inputs
from .wp_checker import DIV_IMPORTS, HEAP_IMPORTS, rules


def prepare(tree: ast.Module, *, external=None):
    """Lower and check admission without traversing symbolic execution paths."""
    functions = [Function(node) for node in lower(tree, external=external)]
    for fn in functions:
        prepare_inputs(fn)
    return functions


def header(imports: str) -> str:
    from .backend import generate

    return imports + _IMPORTS + "\n" + generate([])


def module(functions):
    blocks: list[str] = []
    names = [f.node.name for f in functions]
    checked, imports = append(blocks, functions, 0, names)
    missing = [name for name in names if name not in checked]
    if missing:
        raise ValueError("Missing WP certificate for " + ", ".join(missing))
    return header(imports) + "\n" + "\n\n".join(blocks) + "\n", len(blocks), checked


def bundle(modules: Mapping[str, tuple[str, list[str]]]) -> tuple[str, int]:
    blocks, shared = rules(0, loops=True, heap=True, recursion=True, division=True)
    for label, (source, expected) in modules.items():
        if not label.isidentifier():
            raise ValueError("expected a module identifier")
        functions = prepare(ast.parse(source))
        start = len(blocks)
        checked, _ = append(blocks, functions, 0, expected, shared_rules=shared)
        if (
            not checked
            or set(checked) != set(expected)
            or set(checked) != {f.node.name for f in functions}
        ):
            raise ValueError(f"incomplete standalone WP for {label}")
        blocks[start] = f"-- examples/{label}.py\n" + blocks[start]
    imports = header(DIV_IMPORTS + "\n" + HEAP_IMPORTS + "\n")
    body = "\n\n".join(blocks)
    return f"{imports}\n{body}\n", len(blocks)
