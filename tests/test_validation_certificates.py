"""Whole-function certificates for decisions after successful validation."""

from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

EX = Path(__file__).resolve().parents[1] / "examples"
PAYMENT = (EX / "payment.py").read_text()
QUANTITY = (EX / "quantity.py").read_text()


def test_schema_bounds_are_inputs_and_return_is_proved(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(QUANTITY, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["take_one"]
    proof = path.read_text()
    assert "((of_nat 0) < x0) → ((of_nat 0) ≤ (x0 - (of_nat 1)))" in proof
    bad = proof.replace("goal0 x0 p0", "goal0 (of_nat 1) p0")
    assert bad != proof
    assert prove(bad, report["declarations"])["status"] == "unknown"
    failed, _ = check_source(
        QUANTITY.replace("quantity - 1", "quantity - 2"), require_ir=True, z3_mode="off"
    )
    assert failed["status"] == "disproven" and failed["inputs"] == {"quantity": 1}


def test_validated_handoff_rejects_corrupt_field_or_proof(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(PAYMENT, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["can_confirm", "confirm_response"]
    assert report["ir_unchecked"] == []
    proof = path.read_text()
    assert "IR contract for confirm_response assuming successful validation" in proof
    for old, new in [
        ("= goal9 x0 x1", "= goal9 x1 x0"),
        ("= goal9 x0 x1", "= goal10 x0 x1"),
        ("eqb x3 x1", "eqb x3 x0"),
    ]:
        bad = proof.replace(old, new)
        assert bad != proof
        assert prove(bad, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    "field", ["payment.order_id == order.id", "payment.amount == order.total"]
)
def test_bad_guard_fails_strict_check(field):
    before, sep, after = PAYMENT.partition("def can_confirm")
    source = before + sep + after.replace(field, "True")
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "disproven", report
    assert report["result"] is True
