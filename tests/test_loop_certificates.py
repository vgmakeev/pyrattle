from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

SOURCE = (Path(__file__).resolve().parents[1] / "examples/transfer.py").read_text()


def test_induction_and_callers(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["positive_part", "transfer", "credit"]
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for old, new in [
        ("(v0 + (of_nat 1))", "(v0 + (of_nat 2))"),
        ("(v1 - (of_nat 1))", "v1"),
        ("(ltb (of_nat 0) v1)", "(ltb (of_nat 1) v1)"),
        ("zero x0 x1 v0 v1 = v0", "zero x0 x1 v0 v1 = v1"),
    ]:
        changed = proof.replace(old, new, 1)
        assert changed != proof
        assert prove(changed, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("remaining - 1", "remaining - 0"),
        ("credited + 1", "credited + 2"),
        ("return credited", "return credited - 1"),
    ],
)
def test_invalid_transition_or_result(old, new):
    report, _ = check_source(SOURCE.replace(old, new), z3_mode="off", require_ir=True)
    assert report["status"] in ("unknown", "disproven"), report
    assert report["function"] == "transfer"


def test_two_postconditions_and_reversed_register_names():
    source = (
        SOURCE.replace("remaining", "balance")
        .replace("credited", "total")
        .replace(
            "@requires(lambda amount:",
            "@ensures(lambda start, result: result >= start)\n@requires(lambda amount:",
        )
    )
    report, _ = check_source(source, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert not report["ir_unchecked"]


def test_guard_and_ordered_updates_in_artifact(tmp_path):
    path = tmp_path / "Loops.antt"
    source = (Path(__file__).resolve().parents[1] / "examples/loops.py").read_text()
    report, _ = check_source(source, path, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["parity", "count"]
    proof = path.read_text()
    for old, new in [
        ("(leb (of_nat 2) v0)", "(ltb (of_nat 2) v0)"),
        ("(v0 - (of_nat 2))", "(v0 - (of_nat 1))"),
        ("(v2 + (v0 + x2))", "(v2 + v0)"),
    ]:
        changed = proof.replace(old, new, 1)
        assert changed != proof
        assert prove(changed, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize("guard", ["left != 0", "left > 0", "1 <= left"])
def test_guards_with_different_register_sets(guard):
    source = f"""from pyrattle_verify import requires, ensures, invariant, decreases
@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def drain(n:int)->int:
    left=n
    spare=0
    while {guard}:
        invariant(left >= 0)
        decreases(left)
        left=left-1
        spare=spare+1
    return left
"""
    report, _ = check_source(source, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["drain"]
