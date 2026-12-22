"""Check executable stdlib boundaries and replay each mutated contract in AnTT."""

import ast
import os
import runpy
import subprocess
import sys
from datetime import date
from decimal import Decimal
from pathlib import Path

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.standalone import module, prepare

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples"
QUOTE, TEXT, AGG = (
    (EX / f"{name}.py").read_text()
    for name in ("dataclasses_stdlib", "strings_ownership", "builtins_aggregates")
)

PREFIX = """from pyrattle_verify import ensures, requires, verified

@verified
@requires(lambda items, i: 0 <= i <= len(items))
@ensures(lambda items, i, result: result == any(items[j] > 0 for j in range(i)))
def found(items: list[int], i: int) -> bool:
    return any(items[j] > 0 for j in range(i))
"""

LOOP = """from pyrattle_verify import ensures, requires, invariant, decreases, verified

@verified
@requires(lambda n: n >= 0)
@ensures(lambda items, result: result == sum(items))
def inc(items: list[int], n: int) -> int:
    left = n
    total = sum(items)
    while left > 0:
        invariant(left >= 0 and total == sum(items))
        decreases(left)
        items.append(1)
        total = total + 1
        left = left - 1
    return total
"""

MIXED = """from typing import Protocol, Annotated
from pydantic import BaseModel, ConfigDict, Field
from pyrattle_verify import requires, ensures, verified

class Tag(BaseModel):
    model_config = ConfigDict(frozen=True)
    code: Annotated[str, Field(min_length=1)]

class Port(Protocol):
    key: str

    @requires(lambda code: len(code) > 0)
    @ensures(lambda self, result, code: result == code and self.key == code)
    def store(self, code: str) -> str: ...

@verified
@ensures(lambda port, result: port.key == result)
def put(port: Port, tag: Tag) -> Annotated[str, Field(min_length=1)]:
    return port.store(tag.code)
"""

FLAGS = """from dataclasses import dataclass
from pyrattle_verify import ensures, verified

@dataclass(frozen=True)
class Flags:
    active: bool
    count: int | None
    scores: list[int]

@verified
@ensures(lambda result: result.active)
def activate(value: Flags) -> Flags:
    return Flags(True, value.count, value.scores)

@verified
@ensures(lambda result: result.active)
def pack(count: int | None, scores: list[int]) -> Flags:
    return Flags(True, count, scores)
"""

LIST_FIELD = """from dataclasses import dataclass
from typing import Annotated
from pydantic import Field
from pyrattle_verify import verified, ensures

@dataclass(frozen=True, slots=True)
class A:
    enabled: bool
    values: Annotated[list[int],Field(min_length=1)]

    def __post_init__(self) -> None:
        if len(self.values)<1:
            raise ValueError()

@verified
@ensures(lambda result: len(result.values)>0)
def copy(a:A) -> A:
    return A(a.enabled, a.values)
"""

EXTREMA = """from typing import Annotated
from decimal import Decimal
from datetime import datetime, timedelta
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda a,b,result: result == min(a,b))
def earliest(a: datetime, b: datetime)->datetime:
    return min(b,a)

@verified
@ensures(lambda result: result>= timedelta(0))
def magnitude(a: timedelta)->timedelta:
    return abs(a)

@verified
@ensures(lambda result: result>= Decimal("0.00"))
def positive(a: Annotated[Decimal,2])->Annotated[Decimal,2]:
    return abs(a)
"""

LITERALS = """from pyrattle_verify import verified, ensures
@verified
@ensures(lambda result,a,b: result == (a==b))
def equal(a:str, b:str)->bool:
    return a==b
@verified
@ensures(lambda result: len(result) >= 2)
def fallback(x:str)->str:
    if len(x) < 2:
        return "π🚲"
    return x
"""


@pytest.mark.parametrize(
    "source",
    [QUOTE, TEXT, AGG, PREFIX, LOOP, MIXED, FLAGS, LIST_FIELD, EXTREMA, LITERALS],
)
def test_standalone_stdlib(source):
    report, fns = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["wp_checked"] == [f.node.name for f in fns]
    if source in (QUOTE, TEXT, FLAGS):
        assert "Pydantic" not in str(report.get("assumptions"))
    if source == AGG:
        text, count, _ = module(fns)
        assert "(k : ℕ) × (k <ₙ length xs)" in text
        assert (
            prove(text.replace("xs ++ (v ∷ [])", "xs ++ []", 1), count)["status"]
            != "proven"
        )


@pytest.mark.parametrize(
    ("source", "old", "new"),
    [
        (QUOTE, "q.issued, q.expires, q.status", "q.expires, q.issued, q.status"),
        (
            QUOTE,
            '@requires(lambda q, discount: Decimal("0.00") <= discount <= q.price)\n',
            "",
        ),
        (AGG, "return min(high, max(low, x))", "return max(high, max(low, x))"),
        (AGG, "return abs(a - b)", "return a - b"),
        (AGG, "return any(x < 0 for x in items)", "return True"),
        (AGG, "return any(x < 0 for x in items)", "return False"),
        (AGG, "items.append(v)", "items.append(v + 1)"),
        (AGG, "@requires(lambda items: all(x >= 0 for x in items))\n", ""),
        (
            TEXT,
            "@requires(lambda record, actor: record.owner_id == actor.actor_id)\n",
            "",
        ),
        (LITERALS, 'return "π🚲"', 'return "🚲"'),
        (TEXT, "return record.code", 'return ""'),
        (PREFIX, "i <= len(items)", "i <= len(items) + 1"),
        (LOOP, "items.append(1)", "items.append(2)"),
        (MIXED, "result == code and ", ""),
    ],
)
def test_kernel_rejects_mutation(source, old, new):
    assert source.count(old) == 1
    report, _ = check_source(source.replace(old, new), wp_only=True, z3_mode="off")
    assert report.get("kind") == "wp_obligation" and "failed_goal" in report, report


def test_runtime_without_site_packages():
    script = """
import importlib.util, runpy, sys
sys.path.insert(0, sys.argv[1])
assert importlib.util.find_spec("pydantic") is None
api = runpy.run_path(sys.argv[2])
day = api["date"].today()
d = api["Decimal"]
q = api["Quote"](d("5.20"), day, day, api["Status"].OPEN)
assert api["discount_quote"](q, d("0.10")).price == d("5.10")
"""
    subprocess.run(
        [
            sys.executable,
            "-I",
            "-S",
            "-c",
            script,
            ROOT / "src",
            EX / "dataclasses_stdlib.py",
        ],
        env=os.environ | {"PYRATTLE_VERIFY_ON_IMPORT": "0"},
        check=True,
    )


@pytest.mark.parametrize("mode", ["0", "1"])
def test_strict_runtime(mode, monkeypatch):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    api = runpy.run_path(str(EX / "dataclasses_stdlib.py"))
    day = date(2026, 1, 1)
    q = api["Quote"](Decimal("5.20"), day, day, api["Status"].OPEN)
    assert api["close_quote"](q).status is api["Status"].CLOSED
    object.__setattr__(q, "status", "open")
    with pytest.raises(TypeError):
        api["close_quote"](q)
    object.__setattr__(q, "status", api["Status"].OPEN)
    object.__setattr__(q, "price", Decimal("-1.00"))
    with pytest.raises(ValueError, match="negative price"):
        api["close_quote"](q)
    text = runpy.run_path(str(EX / "strings_ownership.py"))
    rec = text["register"]("λ", "💡\0")
    assert text["read_code"](rec) == "💡\0"
    with pytest.raises(ContractError):
        text["register"]("λ", "💡")
    with pytest.raises(ContractError):
        text["checked_owner"](rec, text["Actor"]("Λ"))

    class Special(str):
        pass

    with pytest.raises(TypeError):
        text["register"](Special("name"), "ok")
    agg = runpy.run_path(str(EX / "builtins_aggregates.py"))
    xs = list(range(1024))
    assert not agg["has_negative"]([])
    assert agg["append_and_sum"](xs, -1) == sum(xs)
    assert agg["has_negative"](xs)
    assert agg["clamp"](20, 2, 8) == 8
    assert agg["abs_diff"](-3, 1) == 4


def test_composite_boundaries(tmp_path, monkeypatch):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", "0")
    path = tmp_path / "flags.py"
    path.write_text(FLAGS)
    flags = runpy.run_path(str(path))
    for args in [(1, None, []), (True, False, []), (False, 0, [True])]:
        with pytest.raises(TypeError):
            flags["activate"](flags["Flags"](*args))
    assert flags["pack"](None, [2, 3]).scores == [2, 3]
    path.write_text(MIXED)
    text = runpy.run_path(str(path))

    class Store:
        key = ""

        def store(self, code):
            self.key = code
            return code

    assert text["put"](Store(), text["Tag"](code="🚲")) == "🚲"
    with pytest.raises(TypeError):
        text["put"](Store(), text["Tag"].model_construct(code=1))


def test_mutable_record_rejected():
    with pytest.raises(ValueError, match="frozen"):
        prepare(ast.parse(FLAGS.replace("frozen=True", "frozen=False")))
