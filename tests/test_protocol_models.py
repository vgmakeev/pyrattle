"""Mixed model arguments, state, record returns and method-level domains."""

import runpy
from datetime import UTC, date, datetime, timedelta, timezone
from decimal import Decimal
from pathlib import Path

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/protocol_models.py"
SOURCE = EXAMPLE.read_text()


@pytest.mark.parametrize("mode", ["0", "1"])
def test_live_protocol_boundary(monkeypatch, mode):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    ns = runpy.run_path(str(EXAMPLE))
    states = ns["OrderStatus"]
    now = datetime(2028, 1, 2, tzinfo=UTC)
    order = ns["Order"](currency="EUR", delivery=date(2028, 2, 1), limit=Decimal(25))
    amount = Decimal("20.25")

    class Port:
        status_value = states.DRAFT
        revisions = 0
        corruption = None

        @property
        def status(self):
            return self.status_value

        def submit(self, order, amount, now, priority):
            self.status_value = states.CONFIRMED
            reply = ns["Receipt"](amount=amount, currency=order.currency, issued=now)
            return reply.model_copy(update=self.corruption)

        def postpone(self, day, delay, status):
            self.revisions += 1
            return day + delay

    port = Port()
    confirm = ns["confirm"]
    receipt = confirm(port, order, amount, now, 1)
    assert receipt.amount == amount and port.status == states.CONFIRMED
    assert ns["reschedule"](
        port, order.delivery, timedelta(days=1), port.status
    ) == date(2028, 2, 2)
    for zone in (None, timezone(timedelta(hours=1))):
        with pytest.raises(TypeError):
            confirm(Port(), order, amount, now.replace(tzinfo=zone), 1)
    with pytest.raises(TypeError):
        confirm(Port(), order, Decimal("20.255"), now, 1)
    with pytest.raises(ContractError):
        confirm(Port(), order, amount, now, 0)
    for patch in (
        {"currency": "CAD"},
        {"amount": 1.0},
        {"issued": now.replace(tzinfo=None)},
    ):
        bad = Port()
        bad.corruption = patch
        with pytest.raises(TypeError):
            confirm(bad, order, amount, now, 1)
    bad = Port()
    bad.status_value = "draft"
    with pytest.raises(TypeError):
        confirm(bad, order, amount, now, 1)
    bad = Port()
    bad.corruption = {"currency": "USD"}
    with pytest.raises(ContractError):
        confirm(bad, order, amount, now, 1)


@pytest.mark.parametrize(
    "before,after",
    [
        (
            "priority: Annotated[int, Field(gt=0)]",
            "priority: Annotated[int, Field(gt=1)]",
        ),
        ("@requires(lambda order, amount: amount <= order.limit)\n", ""),
        ("result.amount == amount", "result.amount >= amount"),
        (
            "@requires(lambda delay: delay >= timedelta(0))\n@ensures(\n    lambda schedule",
            "@ensures(\n    lambda schedule",
        ),
    ],
)
def test_mixed_method_rejected_by_wp(before, after):
    assert before in SOURCE
    report, _ = check_source(
        SOURCE.replace(before, after, 1), wp_only=True, z3_mode="off"
    )
    assert report.get("kind") == "wp_obligation", report
    assert "failed_goal" in report


SCALARS = """from datetime import datetime
from decimal import Decimal
from enum import Enum
from typing import Annotated, Protocol, Literal
from pydantic import Field
from pyrattle_verify import verified, ensures

class State(Enum):
    OPEN = 10
    CLOSED = 20

class Sink(Protocol):
    state: State

    @ensures(lambda result, code: result == code)
    def code(self, code: Literal["X", "Y"]) -> Literal["X", "Y"]: ...

    @ensures(lambda result, value: result == value)
    def stamp(self, value: datetime) -> datetime: ...

    @ensures(lambda result, value: result == value)
    def price(self, value: Annotated[Decimal, Field(decimal_places=2)]) -> Annotated[Decimal, Field(decimal_places=2)]: ...

    @ensures(lambda result, state: result == state)
    def set_state(self, state: State) -> State: ...

    @ensures(lambda result, n: result == n)
    def count(self, n: Annotated[int, Field(gt=0)]) -> Annotated[int, Field(gt=0)]: ...

@verified
@ensures(lambda result,n: result == n)
def process(port: Sink, code: Literal["X", "Y"], now: datetime, amount: Annotated[Decimal, Field(decimal_places=2)], n: Annotated[int, Field(gt=0)]) -> Annotated[int, Field(gt=0)]:
    key = port.code(code)
    assert key == code
    stamp = port.stamp(now)
    assert stamp == now
    price = port.price(amount)
    assert price == amount
    state = port.set_state(State.CLOSED)
    assert state == State.CLOSED
    return port.count(n)
"""


@pytest.mark.parametrize("mode", ["0", "1"])
def test_method_scalar_results(tmp_path, monkeypatch, mode):
    file = tmp_path / "sink.py"
    file.write_text(SCALARS)
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    module = runpy.run_path(str(file))

    class Sink:
        state = module["State"].OPEN

        def identity(self, value):
            return value

        code = stamp = price = set_state = count = identity

    def invoke(sink):
        return module["process"](
            sink, "X", datetime(2028, 1, 1, tzinfo=UTC), Decimal("4.01"), 5
        )

    assert invoke(Sink()) == 5
    for key, value in [
        ("price", Decimal("4.001")),
        ("stamp", datetime(2028, 1, 1)),
        ("code", "Z"),
        ("set_state", 20),
        ("count", True),
    ]:
        sink = Sink()
        setattr(sink, key, lambda _, v=value: v)
        with pytest.raises(TypeError):
            invoke(sink)
