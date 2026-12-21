"""Projection failures must reach the kernel when the mutation is well typed."""

import ast
import runpy
from datetime import UTC, date, datetime, timedelta, timezone
from decimal import Decimal, localcontext
from pathlib import Path

import pytest
from pydantic import ValidationError

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.standalone import bundle, prepare

EX = Path(__file__).resolve().parents[1] / "examples"
ENUM, TIME, MONEY = (
    (EX / f"{n}.py").read_text() for n in ("enums_fsm", "temporal", "money_decimal")
)


def test_replay_all_models():
    sources = {"orders": ENUM, "calendar": TIME, "money": MONEY}
    modules = {
        name: (src, [fn.node.name for fn in prepare(ast.parse(src))])
        for name, src in sources.items()
    }
    text, count = bundle(modules)
    assert text.count(" : Type 0 → Type 1 where") == 1
    assert bundle(modules) == (text, count)
    assert prove(text, count)["status"] == "proven"


@pytest.mark.parametrize(
    "source,before,after,function",
    [
        (
            ENUM,
            "-> OrderStatus:\n    return OrderStatus.CONFIRMED",
            "-> OrderStatus:\n    return OrderStatus.PAID",
            "confirm",
        ),
        (
            ENUM,
            "@requires(lambda order, currency: order.currency == currency)\n",
            "",
            "pay",
        ),
        (ENUM, "status != OrderStatus.PAID", "status != OrderStatus.DRAFT", "cancel"),
        (TIME, "end=window.end +", "end=window.end -", "extend_window"),
        (
            TIME,
            "0 <= days <= (date.max - window.end).days",
            "days >= 0",
            "extend_window",
        ),
        (
            TIME,
            "timedelta(0) <= period",
            "timedelta(microseconds=-1) <= period",
            "renew",
        ),
        (
            TIME,
            "return first.end < second.start",
            "return first.end <= second.start",
            "windows_disjoint",
        ),
        (
            MONEY,
            "return minor_units // people",
            "return minor_units // people + 1",
            "split_amount",
        ),
        (
            MONEY,
            "@requires(lambda balance, debit: debit.amount <= balance.amount)\n",
            "",
            "transfer_same_currency",
        ),
        (
            MONEY,
            "return amount - discount",
            'return amount - discount - Decimal("0.01")',
            "apply_discount",
        ),
    ],
    ids=lambda v: v[:20] if isinstance(v, str) else None,
)
def test_kernel_rejects_mutation(source, before, after, function):
    assert source.count(before) == 1
    report, _ = check_source(source.replace(before, after), wp_only=True, z3_mode="off")
    assert report["ty"] == report["ruff"] == "passed", report
    assert report["status"] == "unknown" and "failed_goal" in report, report
    assert report["kind"] == "wp_obligation" and report["function"] == function


@pytest.mark.parametrize(
    "bad",
    [
        'Decimal("1.005")',
        'Decimal("Infinity")',
        'Decimal("NaN")',
        "Decimal(0.1)",
        "1.0",
    ],
)
def test_bad_constants(bad):
    with pytest.raises(ValueError):
        prepare(ast.parse(MONEY.replace('Decimal("0.00")', bad)))


def test_order_boundary():
    f = runpy.run_path(str(EX / "enums_fsm.py"))
    status = f["OrderStatus"]
    confirmed = f["confirm"](status.DRAFT)
    assert confirmed is status.CONFIRMED
    assert f["cancel"](confirmed) is status.CANCELLED
    with pytest.raises(TypeError):
        f["confirm"]("draft")
    with pytest.raises(ContractError):
        f["cancel"](status.PAID)
    order = f["Order"](status=confirmed, currency="USD")
    assert f["pay"](order, "USD").status is status.PAID
    with pytest.raises(TypeError):
        f["pay"](order, "CAD")
    with pytest.raises(ContractError):
        f["pay"](order, "EUR")
    with pytest.raises(TypeError):
        f["pay"](order.model_copy(update={"status": "confirmed"}), "USD")


def test_calendar_boundary():
    f = runpy.run_path(str(EX / "temporal.py"))
    start = date(2024, 2, 28)
    window = f["BookingWindow"](start=start, end=start)
    assert f["extend_window"](window, 1).end == date(2024, 2, 29)
    assert not f["windows_disjoint"](window, window)
    with pytest.raises(ValidationError):
        f["BookingWindow"](start=start, end=date.min)
    with pytest.raises(ContractError):
        f["extend_window"](window, -1)
    for zone in (None, timezone(timedelta(hours=3))):
        with pytest.raises(TypeError, match="UTC|timezone.utc"):
            f["renew"](datetime(2026, 1, 1, tzinfo=zone), timedelta(seconds=1))
        local = datetime(2026, 1, 1, tzinfo=zone)
        with pytest.raises(ValidationError):
            f["Subscription"](start=local, end=local)
    old = datetime(1969, 12, 31, 23, 59, 59, 999999, tzinfo=UTC)
    assert f["renew"](old, timedelta(microseconds=1)).end == datetime(
        1970, 1, 1, tzinfo=UTC
    )
    with pytest.raises(ContractError):
        f["renew"](old, timedelta(microseconds=-1))


def test_money_boundary():
    f = runpy.run_path(str(EX / "money_decimal.py"))
    amount = Decimal("101.03")
    cent = Decimal("0.01")
    with localcontext() as ctx:
        ctx.prec = 2
        assert f["apply_discount"](amount, cent) == Decimal("101.02")
        assert f["split_amount"](amount, 3) == 3367
        assert ctx.prec == 2
    money = f["Money"](amount=amount, currency="EUR")
    assert f["transfer_same_currency"](money, money).amount == 0
    for invalid in [
        Decimal("NaN"),
        Decimal("-Infinity"),
        Decimal("Infinity"),
        1.0,
        Decimal("1.005"),
        Decimal("1.000"),
        Decimal("1e100000"),
    ]:
        with pytest.raises(TypeError):
            f["apply_discount"](invalid, cent)
        with pytest.raises(TypeError):
            f["transfer_same_currency"](
                money.model_copy(update={"amount": invalid}), money
            )


TAGS = """from enum import Enum, IntEnum
from typing import Literal
from pyrattle_verify import verified, requires, ensures

class Score(IntEnum):
    LOW = 300
    HIGH = 100

class Label(Enum):
    PASS = "yes"
    FAIL = "no"

@verified
@requires(lambda score: score != Score.LOW)
@ensures(lambda result: result == Label.PASS)
def classify(score: Score) -> Label:
    match score:
        case Score.LOW:
            return Label.FAIL
        case Score.HIGH:
            return Label.PASS

@verified
@ensures(lambda result: result == "USD")
def billing(code: Literal["EUR", "USD"]) -> Literal["EUR", "USD"]:
    match code:
        case "EUR":
            return "USD"
        case _:
            return code
"""


ARITH = """from decimal import Decimal
from typing import Annotated
from pydantic import Field
from pyrattle_verify import verified, ensures, requires

@verified
@ensures(lambda result, x: result == x + x)
def twice(x: Annotated[Decimal, Field(decimal_places=2,ge=0,le=1000)]) -> Annotated[Decimal, Field(decimal_places=2)]:
    return x * 2

@verified
@ensures(lambda result: Decimal("0.00") <= result < Decimal("2.00"))
def remainder(x: Annotated[Decimal, Field(decimal_places=2,ge=0)]) -> Annotated[Decimal, Field(decimal_places=2)]:
    return x % Decimal("2.00")

@verified
@ensures(lambda result, x: Decimal("0.00") <= result <= x)
def half(x: Annotated[Decimal, Field(decimal_places=2,ge=0)]) -> Annotated[Decimal, Field(decimal_places=2)]:
    return x // 2

@verified
@requires(lambda x, count: Decimal("0.00") <= x * count <= Decimal("999.99"))
@ensures(lambda x, count, result: result == x * count)
def price(x: Annotated[Decimal, Field(decimal_places=2)], count: int) -> Annotated[Decimal, Field(decimal_places=2, ge=0)]:
    return x * count
"""


DATE = """from datetime import date, timedelta
from pyrattle_verify import verified, ensures, requires

@verified
@requires(lambda x: x < date.max)
@requires(lambda delta: timedelta(0) <= delta <= timedelta(days=1))
@ensures(lambda result, x, delta: result == x + delta and result >= x)
def advance(x: date, delta: timedelta) -> date:
    return x + delta
"""


@pytest.mark.parametrize("source", [TAGS, ARITH, DATE], ids=["tags", "divmod", "dates"])
def test_projection_operators(tmp_path, source):
    path = tmp_path / "operators.py"
    path.write_text(source)
    f = runpy.run_path(str(path))
    if source == TAGS:
        assert f["classify"](f["Score"].HIGH) is f["Label"].PASS
        assert f["billing"]("EUR") == "USD"
        with pytest.raises(TypeError):
            f["classify"](100)
    elif source == ARITH:
        assert f["price"](Decimal("0.12"), 4) == Decimal("0.48")
        assert f["twice"](Decimal("1.23")) == Decimal("2.46")
        assert f["remainder"](Decimal("3.99")) == Decimal("1.99")
        assert f["half"](Decimal("3.99")) == Decimal(1)
    else:
        d = date(2024, 2, 28)
        assert f["advance"](d, timedelta(hours=23)) == d
        assert f["advance"](d, timedelta(days=1)) == date(2024, 2, 29)
