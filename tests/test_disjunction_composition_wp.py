"""Whole-program obligations for boolean contracts and modular direct calls."""

import ast
import importlib
import inspect
import json
import runpy
from datetime import UTC, date, datetime
from decimal import Decimal
from pathlib import Path

import pytest

from pyrattle_verify import VerificationError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.cli import main
from pyrattle_verify.standalone import module, prepare

EX = Path(__file__).resolve().parents[1] / "examples"
FSM = (EX / "enums_fsm.py").read_text()
PORT = (EX / "protocol_models.py").read_text()
IMPORTS = (
    "from pyrattle_verify import verified, ensures, requires, invariant, decreases\n"
)
SCALARS = (
    IMPORTS
    + """
from datetime import date, datetime, timedelta
from decimal import Decimal
from typing import Annotated, Literal
from enum import Enum, IntEnum

class Direction(Enum):
    LEFT=1
    RIGHT=2

class Mode(IntEnum):
    OFF=10
    ON=20

@verified
@requires(lambda v: v==Direction.LEFT or v==Direction.RIGHT)
@ensures(lambda result: result in (Direction.LEFT,Direction.RIGHT))
def same(v:Direction)->Direction:
    return v

@verified
@ensures(lambda result:result==Mode.OFF or result==Mode.ON)
def step(m:Mode)->Mode:
    return m

@verified
@ensures(lambda result,x:(x=="USD" and result=="EUR") or (x=="EUR" and result=="USD"))
def switch(x:Literal["USD","EUR"])->Literal["USD","EUR"]:
    if x=="USD":
        return "EUR"
    return "USD"

@verified
@ensures(lambda result,x:result==x)
def twice(x:Literal["USD","EUR"])->Literal["USD","EUR"]:
    return switch(switch(x))

@verified
@requires(lambda d:d==date(2020,1,1) or d==date(2020,1,2))
@ensures(lambda result:result==date(2020,1,1) or result==date(2020,1,2))
def start(d:date)->date:
    return d

@verified
@requires(lambda a,b:a<=b or a>b)
@ensures(lambda result,a,b:result==a or result==b)
def earlier(a:datetime,b:datetime)->datetime:
    return min(a,b)

@verified
@ensures(lambda result,x:result==x or result==timedelta(0))
def duration(x:timedelta)->timedelta:
    return max(x,timedelta(0))

@verified
@requires(lambda x:x==Decimal("1.00") or x==Decimal("2.00"))
@ensures(lambda result:result==Decimal("2.00") or result==Decimal("1.00"))
def amount(x:Annotated[Decimal,2])->Annotated[Decimal,2]:
    return x

@verified
@requires(lambda s:s=="λ" or s=="β")
@ensures(lambda result:result in ("λ","β"))
def text(s:str)->str:
    return s

@verified
@requires(lambda n:n>=0)
@ensures(lambda result:result==0 or result==1)
def residue(n:int)->int:
    while n>=2:
        invariant(n==0 or n>=1)
        decreases(n)
        n=n-2
    return n
"""
)

HELPER = (
    IMPORTS
    + """
from typing import Annotated
from pydantic import Field

@verified
@requires(lambda n:n<100)
@ensures(lambda result,n:result==min(n,10))
def cap(n:Annotated[int,Field(ge=1)])->int:
    return min(n,10)

@verified
@requires(lambda n:n>=0)
@ensures(lambda result,n:result==n//2)
def halve(n:int)->int:
    return n//2

@verified
@requires(lambda n:1<=n<100)
@ensures(lambda result:0<=result<=5)
def combine(n:int)->int:
    return halve(cap(n))
"""
)

RECORDS = (
    IMPORTS
    + """
from dataclasses import dataclass
from pydantic import BaseModel,ConfigDict,Field
from enum import StrEnum
class Status(StrEnum):
    NEW="new"
    SENT="sent"

@dataclass(frozen=True)
class Request:
    n:int

class Receipt(BaseModel):
    model_config=ConfigDict(frozen=True)
    value:int=Field(ge=0)

@verified
@ensures(lambda result,r:result.value==abs(r.n))
def make(r:Request)->Receipt:
    return Receipt(value=abs(r.n))

@verified
@requires(lambda s:s==Status.NEW or s==Status.SENT)
@ensures(lambda result:result==Status.SENT)
def send(s:Status)->Status:
    return Status.SENT
"""
)

CLIENT = (
    IMPORTS
    + """
from typing import Protocol
from .helpers import Request,Receipt,Status,send,make
class Port(Protocol):
    count:int
    @ensures(lambda self,old_self:self.count==old_self.count+1)
    def tick(self)->None: ...
@verified
@ensures(lambda p,old_p,result,r:p.count==old_p.count+1 and result==abs(r.n))
def process(p:Port,r:Request,s:Status)->int:
    y=make(r)
    z=send(s)
    assert z==Status.SENT
    p.tick()
    return y.value
"""
)

AGGREGATE = (
    IMPORTS
    + """
@verified
@requires(lambda items:all(x>=0 for x in items))
@ensures(lambda result:result>=0)
def total(items:list[int])->int:
    return sum(items)

@verified
@requires(lambda items:all(x>=0 for x in items))
@ensures(lambda result:result>=0)
def read(items:list[int])->int:
    return total(items)

@verified
@ensures(lambda items,result:result==any(x<0 for x in items))
def negative(items:list[int])->bool:
    return any(x<0 for x in items)

@verified
@ensures(lambda items,result:result==any(x<0 for x in items))
def check_negative(items:list[int])->bool:
    return negative(items)

@verified
@ensures(lambda items,result:result==all(x>=0 for x in items))
def valid(items:list[int])->bool:
    return all(x>=0 for x in items)

@verified
@ensures(lambda items,result:result==all(x>=0 for x in items))
def check_valid(items:list[int])->bool:
    return valid(items)
"""
)


@pytest.mark.parametrize("source", [SCALARS, HELPER, RECORDS, AGGREGATE])
def test_replay(source):
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven" and report["obligations"] == 0, report
    proof, n, checked = module(prepare(ast.parse(source)))
    assert checked == report["wp_checked"]
    if source != RECORDS:
        assert "(call " in proof
    assert prove(proof, n)["status"] == "proven"


@pytest.mark.parametrize(
    ("source", "old", "new", "name"),
    [
        (
            FSM,
            "        return OrderStatus.PAID",
            "        return OrderStatus.DRAFT",
            "advance",
        ),
        (
            FSM,
            "        return OrderStatus.PAID",
            "        return OrderStatus.CANCELLED",
            "advance",
        ),
        (HELPER, "1<=n<100", "0<=n<100", "combine"),
        (HELPER, "1<=n<100", "1<=n<=100", "combine"),
        (HELPER, "result==min(n,10)", "result>=1", "combine"),
        (
            PORT,
            "result == amount - bonus",
            "result >= Decimal('0.00')",
            "submit_discounted",
        ),
        (SCALARS, "return switch(switch(x))", "return switch(x)", "twice"),
        (AGGREGATE, "return all(x>=0 for x in items)", "return True", "valid"),
    ],
)
def test_kernel_rejects(source, old, new, name):
    assert old in source
    report, _ = check_source(source.replace(old, new, 1), wp_only=True, z3_mode="off")
    assert report.get("kind") == "wp_obligation" and report["function"] == name, report
    assert "failed_goal" in report


@pytest.mark.parametrize("mode", ["0", "1"])
def test_runtime(monkeypatch, mode, tmp_path, capsys):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    api = runpy.run_path(str(EX / "protocol_models.py"))
    states = api["OrderStatus"]

    class Adapter:
        status_value = states.DRAFT

        @property
        def status(self):
            return self.status_value

        def submit(self, order, amount, now, priority):
            self.status_value = states.CONFIRMED
            return api["Receipt"](amount=amount, currency=order.currency, issued=now)

    order = api["Order"](currency="USD", delivery=date(2027, 1, 1), limit=Decimal(20))
    args = order, Decimal(10), Decimal(2), datetime(2026, 1, 1, tzinfo=UTC), 1
    assert api["submit_discounted"](Adapter(), *args).amount == 8
    monkeypatch.setitem(
        inspect.unwrap(api["submit_discounted"]).__globals__,
        "compute_payable",
        lambda a, b: a,
    )
    with pytest.raises(VerificationError, match="compute_payable"):
        api["submit_discounted"](Adapter(), *args)

    pkg = tmp_path / ("direct_" + mode)
    pkg.mkdir()
    (pkg / "__init__.py").touch()
    (pkg / "helpers.py").write_text(RECORDS)
    client = pkg / "client.py"
    client.write_text(CLIENT)
    code = main(["check", str(client), "--wp-only", "--json", "--z3", "off"])
    report = json.loads(capsys.readouterr().out)
    assert code == 0 and report["linked_wp"] == ["make", "send"], report
    if mode == "1":
        main(["audit", str(client), "--max-mutants", "1", "--json", "--z3", "off"])
        checked = json.loads(capsys.readouterr().out)
        assert (
            checked["baseline"]["linked_wp"] == ["make", "send"]
            and checked["proof_control"] == "passed"
        ), checked
    monkeypatch.syspath_prepend(str(tmp_path))
    mod = importlib.import_module(pkg.name + ".client")

    class Counter:
        count = 0

        def tick(self):
            self.count += 1

    assert mod.process(Counter(), mod.Request(-3), mod.Status.NEW) == 3
    monkeypatch.setattr(mod, "make", lambda r: None)
    with pytest.raises(VerificationError, match="make"):
        mod.process(Counter(), mod.Request(2), mod.Status.NEW)


@pytest.mark.parametrize("source,target", [(FSM, "advance"), (HELPER, "combine")])
def test_audit(tmp_path, capsys, source, target):
    path = tmp_path / "contracts.py"
    path.write_text(source)
    main(["audit", str(path), "--json", "--z3", "off"])
    report = json.loads(capsys.readouterr().out)
    assert (
        report["baseline"]["status"] == "proven" and report["proof_control"] == "passed"
    ), report
    row = next(f for f in report["functions"] if f["function"] == target)
    assert row["counts"].get("wp_rejected", 0) > 0, row


def test_protocol_composes_a_quantified_reader_and_threads_state():
    source = (
        IMPORTS
        + """
from typing import Protocol
class Counter(Protocol):
    count:int
    @ensures(lambda self,old_self:self.count==old_self.count+1)
    def tick(self)->None: ...
"""
        + AGGREGATE.removeprefix(IMPORTS)
        + """
@verified
@requires(lambda items:all(x>=0 for x in items))
@ensures(lambda p,old_p,result:p.count==old_p.count+1 and result>=0)
def measure(p:Counter,items:list[int])->int:
    value=total(items)
    p.tick()
    return value
"""
    )
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report


def test_recursive_callee_uses_totality_theorem():
    source = (
        (EX / "recursion.py").read_text()
        + """

@requires(lambda n:n>=0)
@ensures(lambda n,result:result==2*n)
def public_double(n:int)->int:
    return double_rec(n)
"""
    )
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    report, _ = check_source(
        source.replace("return double_rec(n)\n", "return double_rec(n-1)\n"),
        wp_only=True,
        z3_mode="off",
    )
    assert (
        report.get("kind") == "wp_obligation" and report["function"] == "public_double"
    ), report
