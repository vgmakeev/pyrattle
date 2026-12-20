"""Acceptance and rejection are independent parts of a boolean specification."""

import json
import runpy
from pathlib import Path

import pytest

from pyrattle_verify import ContractError, VerificationError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.cli import main

EX = Path(__file__).resolve().parents[1] / "examples"
PAYMENT = (EX / "payment.py").read_text()
ONE_WAY = PAYMENT.replace("result\n        == (", "not result\n        or (")


def restrictive(source, extra):
    before, sep, after = source.partition("def can_confirm")
    return (
        before
        + sep
        + after.replace(
            "and payment.amount == order.total",
            f"and payment.amount == order.total\n        and {extra}",
        )
    )


def test_strict_by_default_in_cli_directory_and_decorator(tmp_path, capsys):
    path = tmp_path / "partial.py"
    source = (
        (EX / "transfer.py")
        .read_text()
        .replace("decreases(remaining)", "decreases(remaining + 0)")
        .replace("import decreases", "import verified, decreases")
        .replace("@requires", "@verified\n@requires")
    )
    path.write_text(source)
    output = tmp_path / "partial.antt"
    assert main(["check", str(path), "--json", "--emit", str(output)]) == 2
    failure = json.loads(capsys.readouterr().out)
    assert failure["status"] == "unsupported"
    assert failure["ir_unchecked"] == ["transfer", "credit"]
    assert not output.exists()
    assert main(["check", str(tmp_path), "--json"]) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "incomplete"
    with pytest.raises(VerificationError, match="Missing whole-function"):
        runpy.run_path(str(path))
    assert main(["check", str(path), "--paths-only", "--json"]) == 0
    partial = json.loads(capsys.readouterr().out)
    assert partial["coverage_required"] == "paths"
    assert partial["ir_unchecked"] == failure["ir_unchecked"]


@pytest.mark.parametrize("extra", ["payment.amount < 0", "payment.amount == 1"])
def test_valid_payment_rejected_is_a_concrete_failure(tmp_path, extra):
    source = restrictive(PAYMENT, extra)
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "disproven"
    assert report["result"] is False
    witness = report["inputs"]
    assert witness["payment"]["amount"] == witness["order"]["total"]
    assert witness["payment"]["status"] == "paid"
    path = tmp_path / "reject.py"
    path.write_text(source.replace("@verified\n", ""))
    api = runpy.run_path(str(path))
    with pytest.raises(ContractError):
        api["can_confirm"](
            api["Order"](**witness["order"]),
            api["PaymentResponse"](**witness["payment"]),
        )


def test_one_way_decision_keeps_proof_but_explains_weakness():
    report, _ = check_source(
        restrictive(ONE_WAY, "payment.amount < 0"), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven"
    (warning,) = report["warnings"]
    assert warning["rule"] == "one-way-decision"
    assert warning["rejected_match"]["payment"]["status"] == "paid"


def test_impossible_acceptance_has_a_distinct_warning():
    source = restrictive(
        PAYMENT.replace("payment.amount > 0", "payment.amount < 0"),
        "payment.amount < 0",
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven"
    assert [w["rule"] for w in report["warnings"]] == ["impossible-acceptance"]


def test_default_artifact_proves_converse_at_json_boundary(tmp_path, capsys):
    path = tmp_path / "Lib.antt"
    assert (
        main(
            [
                "check",
                str(EX / "payment.py"),
                "--emit",
                str(path),
                "--json",
                "--z3",
                "off",
            ]
        )
        == 0
    )
    report = json.loads(capsys.readouterr().out)
    assert report["coverage_required"] == "whole-function"
    assert "warnings" not in report
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    head, sep, tail = proof.rpartition("-- IR contract for confirm_response")
    assert sep and "(x3 ≡ x1) →" in tail
    bad = head + sep + tail.replace("(x3 ≡ x1) →", "(x3 ≡ x0) →", 1)
    assert prove(bad, report["declarations"])["status"] == "unknown"


def test_plain_integer_decision_does_not_need_pydantic():
    source = """from pyrattle_verify import ensures

@ensures(lambda result, x: result == (x >= 0))
def nonnegative(x: int) -> bool:
    return x >= 0
"""
    good, _ = check_source(source, require_ir=True, z3_mode="off")
    assert good["ir_checked"] == ["nonnegative"]
    bad, _ = check_source(
        source.replace("return x >= 0", "return x > 0"), require_ir=True, z3_mode="off"
    )
    assert bad["status"] == "disproven" and bad["inputs"] == {"x": 0}


def test_one_way_warning_visible_at_import_and_in_cli(tmp_path, capsys):
    path = tmp_path / "legacy.py"
    path.write_text(ONE_WAY)
    with pytest.warns(UserWarning, match="can_confirm.*one-way-decision"):
        runpy.run_path(str(path))
    assert main(["check", str(path), "--z3", "off"]) == 0
    assert "[one-way-decision]" in capsys.readouterr().out


@pytest.mark.parametrize("mode", ["off", "auto"])
def test_unconditional_refusal_is_disproven_before_coverage_fallback(mode):
    start = PAYMENT.index("    return (", PAYMENT.index("def can_confirm"))
    source = (
        PAYMENT[:start]
        + "    return False\n\n\n"
        + PAYMENT[PAYMENT.index("@verified") :]
    )
    report, _ = check_source(source, require_ir=True, z3_mode=mode)
    assert report["status"] == "disproven"
    assert report["result"] is False
    assert report["inputs"]["payment"]["amount"] == report["inputs"]["order"]["total"]
