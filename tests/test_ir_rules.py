"""The kernel checks both the abstract bind rule and every application."""

from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

EX = Path(__file__).resolve().parents[1] / "examples"
RULE = "v contract k post callee continuation = continuation v callee"

CHAIN = """from pyrattle_verify import requires,ensures

@requires(lambda n: n >= 0)
@ensures(lambda result,n: result == n+1 and result > 0)
def inc(n:int)->int:
    return n+1

@requires(lambda x: x >= 0)
@ensures(lambda x,result: result == 2*x+5)
def after(x:int)->int:
    y = inc(x)
    twice = y * 2
    return twice + 3
"""


def artifact(source, path):
    report, _ = check_source(source, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    proof = path.read_text()
    assert RULE in proof and "λ w evidence." in proof
    return proof, report["declarations"]


@pytest.mark.parametrize("example", ["balance", "stock", "transfer"])
def test_called_integer_theorems_are_composed_in_the_kernel(example, tmp_path):
    proof, count = artifact((EX / f"{example}.py").read_text(), tmp_path / "Lib.antt")
    assert prove(proof, count)["status"] == "proven"
    # The abstract rule cannot use a different integer at the continuation.
    corrupt = proof.replace(
        RULE, RULE.replace("continuation v callee", "continuation (of_nat 0) callee")
    )
    assert corrupt != proof
    assert prove(corrupt, count)["status"] == "unknown"


def test_checked_substitution_uses_an_arbitrary_result(tmp_path):
    proof, count = artifact(CHAIN, tmp_path / "Lib.antt")
    assert "λ w. ((w * (of_nat 2)) + (of_nat 3))" in proof
    for old, new in [
        ("(w * (of_nat 2))", "(w * (of_nat 3))"),
        ("evidence.0 evidence.1", "evidence.1 evidence.0"),
        ("λ w evidence. goal3 x0 w", "λ w evidence. goal3 x0 x0"),
    ]:
        corrupt = proof.replace(old, new, 1)
        assert corrupt != proof
        assert prove(corrupt, count)["status"] == "unknown", old


def test_guarded_callee_clause_requires_caller_evidence(tmp_path):
    source = """from pyrattle_verify import ensures,requires
@ensures(lambda x,result: not (x >= 0) or result == x)
def clip(x:int)->int:
    return 0 if x < 0 else x

@requires(lambda n: n>=0)
@ensures(lambda n,result: result==n)
def keep(n:int)->int:
    return clip(n)
"""
    proof, _ = artifact(source, tmp_path / "Lib.antt")
    assert "λ w. ((w ≡ x0))" in proof
    bad, _ = check_source(
        source.replace("@requires(lambda n: n>=0)", ""), require_ir=True, z3_mode="off"
    )
    assert bad["status"] != "proven", bad


def test_three_clauses_use_a_flat_product(tmp_path):
    source = CHAIN.replace("result > 0", "result > 0 and result >= n")
    proof, _ = artifact(source, tmp_path / "Lib.antt")
    assert "evidence.0 evidence.1 evidence.2" in proof
