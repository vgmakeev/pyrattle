"""Inject translation faults after ordinary lowering, without using a solver."""

import ast
from dataclasses import replace
from pathlib import Path

import pytest

from pyrattle_verify import python_ir as ir
from pyrattle_verify.frontend import lower
from pyrattle_verify.loop_audit import audit_loops

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def functions(file):
    tree = ast.parse((EXAMPLES / file).read_text())
    nodes = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    for fn in lower(tree):
        yield nodes[fn.name], fn


def expect_rejection(node, fn, body):
    with pytest.raises(ValueError, match="while translation differs"):
        audit_loops(node, replace(fn, body=tuple(body)))


@pytest.mark.parametrize(
    "file",
    [
        "loops.py",
        "branch_loop.py",
        "packing.py",
        "nested.py",
        "transfer.py",
        "cell_loop.py",
    ],
)
def test_supported_loops_are_checked_even_when_ir_omits_the_whole_loop(file):
    for node, fn in functions(file):
        audit_loops(node, fn)
        if any(isinstance(n, ast.While) for n in ast.walk(node)):
            expect_rejection(
                node, fn, [s for s in fn.body if not isinstance(s, ir.Loop)]
            )


def test_changed_alias_signed_index_owner_and_sequential_updates():
    (node, fn), *_ = functions("cell_loop.py")
    alias, initial, left, loop, tail = fn.body
    store, update = loop.body
    expect_rejection(
        node, fn, (replace(alias, value=ir.Read("other", alias.lineno)), *fn.body[1:])
    )
    for altered in (
        replace(store, index=-1),
        replace(store, owner=ir.Read("amounts", store.lineno)),
        replace(
            store, value=replace(store.value, left=replace(store.value.left, key=1))
        ),
        replace(store, value=replace(store.value, op=ast.Sub)),
        replace(store, value=replace(store.value, right=2)),
    ):
        expect_rejection(
            node,
            fn,
            (alias, initial, left, replace(loop, body=(altered, update)), tail),
        )
    for altered in (
        replace(loop, body=(update, store)),
        replace(loop, body=(store, update, update)),
        replace(loop, test=replace(loop.test, op=ast.GtE)),
        replace(loop, invariant=loop.invariant[:-1]),
        replace(loop, measure=0),
        replace(loop, writes=()),
        replace(loop, body=(ir.Pop(store.owner, None, store.lineno), update)),
    ):
        expect_rejection(node, fn, (alias, initial, left, altered, tail))


def test_nested_conditional_and_inner_loop():
    ((node, fn),) = functions("packing.py")
    *prefix, outer, tail = fn.body
    assign, inner, update = outer.body
    (branch,) = inner.body
    for changed in (
        replace(branch, yes=branch.no, no=branch.yes),
        replace(branch, test=replace(branch.test, op=ast.Gt)),
        replace(branch, yes=branch.yes[::-1]),
    ):
        bad = replace(inner, body=(changed,))
        expect_rejection(
            node, fn, (*prefix, replace(outer, body=(assign, bad, update)), tail)
        )


def test_unsupported_source_constructs_opt_out():
    for prefix in [
        "for i in range(2):\n    y = i",
        "match left:\n    case 1:\n        y = 0",
    ]:
        (node, fn), *_ = functions("cell_loop.py")
        node.body[:0] = ast.parse(prefix).body
        audit_loops(node, replace(fn, body=()))
