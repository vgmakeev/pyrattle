"""A nested while must carry the inner exit back to the outer induction."""

import ast
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

SOURCE = (Path(__file__).resolve().parents[1] / "examples/nested.py").read_text()


def test_nested_artifact_checks_both_iterations_and_their_handoff(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven" and report["ir_checked"] == ["pack"], report
    text = path.read_text()
    assert text.count("-- Nested while") == 2
    for before, after in [
        ("(v3 - (of_nat 1))", "v3"),
        ("(v4 + (of_nat 1))", "v4"),
        ("(ltb (of_nat 0) v3)", "(ltb (of_nat 1) v3)"),
        ("(ltb (of_nat 0) v2)", "(ltb (of_nat 1) v2)"),
        ("x0 v3 v4 (v2 -", "x0 v3 v1 (v2 -"),
        ("(up (of_nat 3))", "(up (of_nat 0))"),
    ]:
        corrupted = text.replace(before, after, 1)
        assert corrupted != text
        assert prove(corrupted, report["declarations"])["status"] == "unknown", before


@pytest.mark.parametrize(
    "before,after",
    [
        ("packed += 1", "packed += 2"),
        ("left -= 1", "left -= 0"),
        ("left = 3", "left = 2"),
        ("pending -= 1", "pending -= 0"),
        ("return packed", "return left"),
    ],
)
def test_invalid_nested_program_is_not_certified(before, after):
    # Exercise the induction obligations even if ty can already diagnose
    # a nonterminating loop from the literal reset.
    functions = translate(ast.parse(SOURCE.replace(before, after)))
    report = verify(functions, require_ir=True, z3_mode="off")
    assert report["status"] in ("unknown", "disproven"), report


def test_missing_inner_invariant_or_exit_claim_is_rejected():
    for index in (3, 6, 8, 9, 11, 12):
        (fn,) = translate(ast.parse(SOURCE))
        fn.goals.pop(index)
        with pytest.raises(ValueError, match="nested loop obligations"):
            verify([fn], z3_mode="off", require_ir=True)


def test_checked_caller_can_use_nested_contract():
    report, _ = check_source(
        SOURCE
        + """
@requires(lambda n:n>=0)
@ensures(lambda n,result:result==3*n+3)
def run(n:int)->int:
    return pack(n+1)
""",
        require_ir=True,
        z3_mode="off",
    )
    assert report["status"] == "proven" and report["ir_checked"] == ["pack", "run"], (
        report
    )


def test_three_independent_induction_budgets():
    source = """from pyrattle_verify import decreases, ensures, invariant, requires

@requires(lambda n: n >= 0)
@ensures(lambda result, n: result == n)
def traverse(n: int) -> int:
    rows = n
    middle = 0
    col = 0
    done = 0
    while rows > 0:
        invariant(0 <= rows and rows + done == n)
        decreases(rows)
        middle = n
        while middle > 0:
            invariant(0 <= middle and rows + done == n)
            decreases(middle)
            col = n
            while col > 0:
                invariant(0 <= col)
                decreases(col)
                col -= 1
            middle -= 1
        rows -= 1
        done += 1
    return done
"""
    (fn,) = translate(ast.parse(source))
    assert verify([fn], z3_mode="off", require_ir=True)["status"] == "proven"
