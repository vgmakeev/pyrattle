"""Static proofs, actual Pydantic calls, rejected validation bypasses."""

import json
import runpy
from pathlib import Path

import pytest
from pydantic import ValidationError

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.cli import main

PAYMENT = Path(__file__).resolve().parents[1] / "examples/payment.py"
SOURCE = PAYMENT.read_text()
HANDOFF = """    payment = PaymentResponse.model_validate_json(content)
    return can_confirm(order, payment)"""


def check(tmp_path, capsys, source, exit_code, mode="auto"):
    file = tmp_path / "case.py"
    file.write_text(source)
    status = main(["check", str(file), "--json", "--z3", mode])
    data = json.loads(capsys.readouterr().out)
    assert status == exit_code, data
    return data


def test_schema_and_handoff(tmp_path, capsys):
    report = check(tmp_path, capsys, SOURCE, 0, "off")
    assert report["status"] == "proven"
    assert report["assumptions"] and report["obligations"] >= 4
    [event] = report["validations"]
    assert event["model"] == "PaymentResponse"
    assert event["method"] == "model_validate_json"
    assert event["input"] == "content"
    assert event["function"] == "confirm_response"


def test_runtime_json_and_revalidation():
    api = runpy.run_path(str(PAYMENT))
    order = api["Order"](id=7, total=100)
    confirm = api["confirm_response"]
    payload = {"order_id": 7, "amount": 100, "status": "paid"}
    raw = json.dumps(payload).encode()
    assert confirm(order, raw) is True
    for mismatch in ({"order_id": 4}, {"amount": 99}, {"status": "failed"}):
        assert (
            confirm(order=order, content=json.dumps(payload | mismatch).encode())
            is False
        )
    for bad in (
        b"",
        b"{",
        b"{}",
        *(
            json.dumps(payload | change).encode()
            for change in (
                {"amount": 0},
                {"amount": "100"},
                {"amount": True},
                {"status": "unknown"},
            )
        ),
    ):
        with pytest.raises(ValidationError):
            confirm(order, bad)
    with pytest.raises(ValidationError):
        confirm(api["Order"].model_construct(id=7, total=-1), raw)
    with pytest.raises(ValidationError):
        api["can_confirm"](
            order, api["PaymentResponse"].model_construct(**(payload | {"amount": -10}))
        )
    with pytest.raises(TypeError):
        confirm(order, raw.decode())


@pytest.mark.parametrize(
    "guard",
    [
        'payment.status == "paid"',
        "payment.order_id == order.id",
        "payment.amount == order.total",
    ],
)
def test_mutant_replays_against_real_model(tmp_path, capsys, guard):
    before, sep, after = SOURCE.partition("def can_confirm")
    mutant = before + sep + after.replace(guard, "True")
    report = check(tmp_path, capsys, mutant, 1)
    assert report["status"] == "disproven"
    assert report["result"] is True
    inputs = report["inputs"]
    assert inputs["payment"]["status"] in ("paid", "failed")
    # Replay only this test's fixed source, without import-time verification.
    file = tmp_path / "mutant.py"
    file.write_text(mutant.replace("@verified\n", ""))
    api = runpy.run_path(str(file))
    with pytest.raises(ContractError):
        api["can_confirm"](
            api["Order"](**inputs["order"]), api["PaymentResponse"](**inputs["payment"])
        )


@pytest.mark.parametrize(
    "replacement",
    [
        "    return can_confirm(order, content)",
        """    payment = PaymentResponse.model_construct(order_id=1, amount=1, status="paid")
    return can_confirm(order, payment)""",
        """    payment = PaymentResponse.model_validate_json(content)
    payment = payment.model_copy(update={"amount": -1})
    return can_confirm(order, payment)""",
        """    if content:
        payment = PaymentResponse.model_validate_json(content)
        return can_confirm(order, payment)
    return True""",
        """    payment = PaymentResponse.model_validate_json(content)
    return True""",
    ],
)
def test_external_data_cannot_bypass_validation(tmp_path, capsys, replacement):
    report = check(tmp_path, capsys, SOURCE.replace(HANDOFF, replacement), 2)
    assert report["status"] == "unsupported"


def test_model_validate_dict(tmp_path, capsys):
    source = SOURCE.replace("content: bytes", "content: dict[str, object]").replace(
        "model_validate_json", "model_validate"
    )
    assert (
        check(tmp_path, capsys, source, 0)["validations"][0]["method"]
        == "model_validate"
    )
    api = runpy.run_path(str(tmp_path / "case.py"))
    with pytest.raises(ValidationError):
        api["confirm_response"](api["Order"](id=1, total=10), {"amount": -1})


def test_predicate_checked_with_actual_model_type(tmp_path, capsys):
    source = SOURCE.replace("payment.amount > 0", "payment.missing > 0")
    report = check(tmp_path, capsys, source, 2)
    assert report["stage"] == "ty"
    assert any(
        d["contract"] and "missing" in d["message"] for d in report["diagnostics"]
    )


SCALAR = """from typing import Annotated
from pydantic import BaseModel, ConfigDict, Field, validate_call
from pyrattle_verify import ensures

class Count(BaseModel):
    model_config = ConfigDict(frozen=True)
    amount: Annotated[int, Field(gt=0, le=50)]

@validate_call
@ensures(lambda result: 0 <= result < 50)
def take_one(amount: Annotated[int, Field(ge=1, lt=51)]) -> int:
    return amount - 1

@ensures(lambda result: result >= 0)
def consume(data: Count) -> int:
    return take_one(data.amount)
"""


def test_annotated_becomes_a_check_on_the_caller(tmp_path, capsys):
    assert check(tmp_path, capsys, SCALAR, 0)["status"] == "proven"
    fn = runpy.run_path(str(tmp_path / "case.py"))["take_one"]
    with pytest.raises(ValidationError):
        fn(0)
    assert fn(50) == 49
    bad = check(tmp_path, capsys, SCALAR.replace("gt=0", "ge=0"), 1)
    assert bad["inputs"] == {"data": {"amount": 0}}
    assert bad["obligation"] == "requires take_one.amount"


@pytest.mark.parametrize(
    "old,new",
    [
        ("gt=0, le=50", "gt=0, le=50, multiple_of=2"),
        ("gt=0, le=50", "gt=0, le=50, default=-1"),
        ("@validate_call\n", ""),
        (
            "    return take_one(data.amount)",
            "    data.amount = -1\n    return take_one(data.amount)",
        ),
    ],
)
def test_unmodeled_features_are_rejected(tmp_path, capsys, old, new):
    assert (
        check(tmp_path, capsys, SCALAR.replace(old, new), 2)["status"] == "unsupported"
    )


def test_schema_assumptions_are_not_silently_strengthened(tmp_path, capsys):
    source = SCALAR.replace("gt=0, le=50", "gt=10, le=1")
    assert check(tmp_path, capsys, source, 1)["status"] == "inconsistent"


def test_native_pydantic_return_is_a_goal_not_an_assumption(tmp_path, capsys):
    source = PAYMENT.with_name("quantity.py").read_text()
    assert check(tmp_path, capsys, source, 0)["obligations"] == 1
    fn = runpy.run_path(str(tmp_path / "case.py"))["take_one"]
    assert fn(1) == 0
    for invalid in (0, True, "1"):
        with pytest.raises(ValidationError):
            fn(invalid)
    report = check(tmp_path, capsys, source.replace("quantity - 1", "quantity - 2"), 1)
    assert report["obligation"] == "return Field"
    assert report["inputs"] == {"quantity": 1}
    assert report["result"] == -1
    with pytest.raises(ValidationError):
        runpy.run_path(str(tmp_path / "case.py"))["take_one"](1)
    assert (
        check(tmp_path, capsys, source.replace(", validate_return=True", ""), 2)[
            "status"
        ]
        == "unsupported"
    )


def test_schema_field_can_supply_a_bounded_parameter(tmp_path, capsys):
    source = (
        SCALAR
        + """
def parse_count(body: str) -> int:
    payload = Count.model_validate_json(body)
    return take_one(payload.amount)
"""
    )
    [event] = check(tmp_path, capsys, source, 0)["validations"]
    assert event["target"] == "take_one"
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(source, artifact, require_ir=True, z3_mode="off")
    assert report["ir_checked"] == ["take_one", "consume", "parse_count"]
    proof = artifact.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    head, marker, tail = proof.rpartition("-- IR contract for parse_count")
    assert marker and "x0 - (of_nat 1)" in tail
    bad = head + marker + tail.replace("x0 - (of_nat 1)", "x0 + (of_nat 1)", 1)
    assert prove(bad, report["declarations"])["status"] == "unknown"
    assert runpy.run_path(str(tmp_path / "case.py"))["parse_count"]('{"amount":2}') == 1
    report = check(
        tmp_path,
        capsys,
        source.replace(
            "return take_one(payload.amount)", "return take_one(payload.amount - 1)"
        ),
        1,
    )
    assert report["function"] == "parse_count"
    assert report["inputs"] == {"payload": {"amount": 1}}


def test_no_checked_module_execution_for_pydantic(tmp_path, capsys):
    flag = tmp_path / "executed"
    source = SOURCE.replace(
        "    id: int",
        f"    trigger: int = open({str(flag)!r}, 'w').write('executed')\n    id: int",
    )
    assert check(tmp_path, capsys, source, 2)["status"] == "unsupported"
    assert not flag.exists()
