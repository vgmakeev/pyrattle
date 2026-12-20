"""The kernel must connect the separate goal proofs to the encoded result."""

import ast
import json
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, generate, prove, verify
from pyrattle_verify.cli import main
from pyrattle_verify.frontend import translate

EX = Path(__file__).resolve().parents[1] / "examples"


def test_strict_artifact_and_corrupt_branch(tmp_path, capsys):
    path = tmp_path / "Lib.antt"
    assert (
        main(
            [
                "check",
                str(EX / "distance.py"),
                "--require-ir",
                "--json",
                "--emit",
                str(path),
            ]
        )
        == 0
    )
    report = json.loads(capsys.readouterr().out)
    assert report["schema_version"] == 1
    assert report["ir_checked"] == ["distance"]
    assert (report["obligations"], report["declarations"]) == (6, 17)
    proof = path.read_text()
    assert prove(proof, 17)["status"] == "proven"
    bad = proof.replace("λ b0. goal3 ", "λ b0. goal0 ")
    assert bad != proof
    assert prove(bad, 17)["status"] == "unknown"


def test_missing_path_is_rejected():
    functions = translate(ast.parse((EX / "distance.py").read_text()))
    del functions[0].goals[3:]
    with pytest.raises(ValueError, match="IR paths"):
        verify(functions)


def test_valid_proof_of_wrong_expression_is_rejected():
    source = """from pyrattle_verify import ensures
@ensures(lambda result: result >= 0)
def f(x: int) -> int:
    return x
"""
    (fn,) = translate(ast.parse(source))
    (fake,) = translate(ast.parse(source.replace("return x", "return 0")))
    fn.goals = fake.goals
    assert prove(generate([(fn, fn.goals[0])]), 1)["status"] == "proven"
    result = verify([fn], z3_mode="off")
    assert result["status"] == "unknown" and result["stage"] == "ir"


def test_true_claim_with_invalid_path_premise_is_rejected():
    source = """from pyrattle_verify import ensures
@ensures(lambda result: result >= 0)
def f(x: int) -> int:
    if x < 0:
        return -x
    return x
"""
    (fn,) = translate(ast.parse(source))
    fn.goals[0].facts = fn.goals[1].facts
    fn.goals[0].claim = fn.goals[1].claim
    assert prove(generate([(fn, g) for g in fn.goals]), 2)["status"] == "proven"
    report = verify([fn], z3_mode="off")
    assert report["status"] == "unknown" and report["stage"] == "ir"


@pytest.mark.parametrize("op", ["<", "<=", ">", ">=", "==", "!="])
def test_nested_branches_and_preconditions(op):
    source = f"""from pyrattle_verify import requires, ensures
@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def f(x: int, n: int) -> int:
    if x {op} n:
        if x < 0:
            return -x
        return x
    n += 1
    return n
"""
    report, _ = check_source(source, require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["f"]


def test_contract_call_and_tampered_arguments(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(
        (EX / "balance.py").read_text(), path, require_ir=True, z3_mode="off"
    )
    assert report["ir_checked"] == ["withdraw", "try_payment"]
    assert report["ir_unchecked"] == []
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for old, new in (
        ("goal11 x0 x1 (goal6", "goal11 x1 x0 (goal6"),
        ("goal6 x0 x1 p0", "goal7 x0 x1 p0"),
    ):
        bad = proof.replace(old, new)
        assert bad != proof
        assert prove(bad, report["declarations"])["status"] == "unknown"


def test_mixed_coverage_and_strict_refusal():
    source = (
        (EX / "transfer.py")
        .read_text()
        .replace("decreases(remaining)", "decreases(remaining + 0)")
    )
    report, _ = check_source(source)
    assert report["ir_checked"] == ["positive_part"]
    assert report["ir_unchecked"] == ["transfer", "credit"]
    strict, _ = check_source(source, require_ir=True)
    assert strict["status"] == "unsupported"
    assert strict["ir_unchecked"] == ["transfer", "credit"]
    assert "counter loop" in strict["ir_unchecked_reasons"]["transfer"]
    assert (
        strict["ir_unchecked_reasons"]["credit"] == "Uncertified dependencies: transfer"
    )


CALLS = """from pyrattle_verify import requires, ensures

@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def inc(x: int) -> int:
    return x + 1

@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == n + 2)
def twice(n: int) -> int:
    a = inc(n)
    assert a > 0
    return inc(a)
"""


def test_call_chain_and_assertion():
    report, _ = check_source(CALLS, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["inc", "twice"]


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("a = inc(n)", "a = inc(n - 1)"),
        ("return x + 1", "return x"),
    ],
)
def test_invalid_calls_and_assertions(old, new):
    report, _ = check_source(CALLS.replace(old, new), require_ir=True, z3_mode="off")
    assert report["status"] == "disproven", report


def test_alias_updates_do_not_leak_between_arms(tmp_path):
    source = """from pyrattle_verify import ensures
@ensures(lambda result: result >= 0)
def update(x: int) -> int:
    values = [0]
    alias = values
    if x < 0:
        alias.append(-x)
    return values[-1]
"""
    path = tmp_path / "Lib.antt"
    report, _ = check_source(source, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    proof = path.read_text()
    bad = proof.replace("goal0 x0 (omega linear)", "goal1 x0 (omega linear)")
    assert bad != proof
    assert prove(bad, report["declarations"])["status"] == "unknown"


def test_abstract_call_result_is_not_a_concrete_witness():
    report, _ = check_source(
        CALLS.replace("assert a > 0", "assert a > 1"), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "unknown", report
    assert report["obligation"] == "assertion" and report["abstract_state"]


def test_nested_calls_with_branch_local_symbols_and_reordered_arguments():
    source = """from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def absolute(x: int) -> int:
    if x < 0:
        return -x
    return x

@ensures(lambda result: result >= 0)
def choose(a: int, b: int) -> int:
    if a < b:
        return absolute(a)
    y = absolute(b)
    return y + 1

@ensures(lambda result: result >= 0)
def composed(a: int, b: int) -> int:
    n = choose(b,a)
    return choose(n,n)
"""
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["absolute", "choose", "composed"]


def test_finite_loop_rejects_changed_break_and_slice_order(tmp_path):
    path = tmp_path / "batches.antt"
    report, _ = check_source(
        (EX / "batches.py").read_text(), path, require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven"
    proof = path.read_text()
    for function, original, replacement in [
        ("available", "ltb x0", "ltb x1"),
        ("spread", "x0 - (x2", "x2 - (x0"),
    ]:
        head, marker, tail = proof.partition(f"-- IR contract for {function}\n")
        assert marker and original in tail.splitlines()[0]
        changed = head + marker + tail.replace(original, replacement, 1)
        assert prove(changed, report["declarations"])["status"] == "unknown"
