"""Cross-check continuations at joins of finite paths and inductive loops."""

import ast
from dataclasses import replace
from pathlib import Path

import pytest

from pyrattle_verify.backend import prove, verify
from pyrattle_verify.frontend import translate
from pyrattle_verify.python_ir import Loop

PACKING = (Path(__file__).resolve().parents[1] / "examples/packing.py").read_text()
SIBLINGS = """from pyrattle_verify import requires, ensures, decreases, invariant

@requires(lambda n: n >= 0)
@ensures(lambda result, n: result == n)
@ensures(lambda result: result >= 0)
def drain(n:int)->int:
    if n==0:
        return 0
    left=n
    done=0
    while left>0:
        invariant(left>=0 and left+done==n)
        decreases(left)
        left-=1
        done+=1
    back=0
    while done>0:
        invariant(done>=0 and done+back==n)
        decreases(done)
        if done>=2 and back<n:
            done-=2
            back+=2
        else:
            done-=1
            back+=1
    return back
"""
CONDITIONAL = """from pyrattle_verify import requires, ensures, decreases, invariant

@requires(lambda n: n >= 0)
@ensures(lambda result, n: result == n)
def split(n:int)->int:
    remaining=n
    subtotal=0
    tick=0
    while remaining>0:
        invariant(remaining>=0 and remaining+subtotal==n)
        decreases(remaining)
        if remaining!=1:
            tick=2
            while tick>0:
                invariant(tick>=0 and remaining+subtotal+tick==n+2)
                decreases(tick)
                tick-=1
                subtotal+=1
            remaining-=2
        else:
            remaining-=1
            subtotal+=1
    return subtotal
"""


@pytest.mark.parametrize(
    "source,count", [(PACKING, 16), (SIBLINGS, 22), (CONDITIONAL, 16)]
)
def test_inductive_continuations(source, count, tmp_path):
    path = tmp_path / "proof.antt"
    report = verify(translate(ast.parse(source)), path, z3_mode="off", require_ir=True)
    assert report["status"] == "proven" and report["obligations"] == count, report
    text = path.read_text()
    assert prove(text, report["declarations"])["status"] == "proven"
    if source == PACKING:
        for old, new in (
            ("(leb (of_nat 2) v3)", "(ltb (of_nat 2) v3)"),
            ("(v4 + (of_nat 2))", "(v4 + (of_nat 1))"),
        ):
            mutant = text.replace(old, new, 1)
            assert mutant != text
            assert prove(mutant, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    "source,before,after",
    [
        (PACKING, "packed += 2", "packed += 3"),
        (SIBLINGS, "back+=2", "back+=1"),
        (CONDITIONAL, "remaining-=2", "remaining-=1"),
    ],
)
def test_wrong_branch_cannot_prove_the_enclosing_loop(source, before, after):
    assert source.count(before) == 1
    report = verify(
        translate(ast.parse(source.replace(before, after))),
        z3_mode="off",
        require_ir=True,
    )
    assert report["status"] in {"unknown", "disproven"}, report


def test_outer_registers_must_include_writes_inside_inner_branches():
    (fn,) = translate(ast.parse(PACKING))
    *prefix, outer, returned = fn.node.body
    assert isinstance(outer, Loop)
    assert "packed" in outer.writes
    changed = replace(outer, writes=tuple(k for k in outer.writes if k != "packed"))
    broken = replace(fn, node=replace(fn.node, body=(*prefix, changed, returned)))
    with pytest.raises(ValueError, match="register layout"):
        verify([broken], z3_mode="off", require_ir=True)
