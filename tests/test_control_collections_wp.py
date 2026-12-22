"""Regression checks for outcome routing, structural records and symbolic maps."""

import ast
import runpy
from contextlib import contextmanager
from pathlib import Path
from typing import override

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.standalone import bundle, prepare

EX = Path(__file__).resolve().parents[1] / "examples"
FILES = ("exceptions_context", "unions_nested", "sets_dicts_graphs")
CONTROL, RECORDS, MAPS = ((EX / (name + ".py")).read_text() for name in FILES)

DYNAMIC = """from pyrattle_verify import verified, ensures, requires

@verified
@ensures(lambda d, k, result: result == d.get(k, 0))
def lookup(d: dict[str, int], k: str) -> int:
    if k not in d:
        return 0
    return d[k]

@verified
@ensures(lambda s, x, result: result == (x in s))
def contains(s: set[str], x: str) -> bool:
    return x in s

@verified
@ensures(lambda left, k: k not in left)
@ensures(lambda right, k: k in right)
@ensures(lambda result: result == 0)
def move(left: set[int], right: set[int], k: int) -> int:
    left.discard(k)
    right.add(k)
    return 0

@verified
@ensures(lambda before, after, k, result: result == after[k] and result == before.get(k, 0))
def copy(before: dict[int, int], after: dict[int, int], k: int) -> int:
    after[k] = before.get(k, 0)
    return after[k]
"""

MODELS = """from pydantic import BaseModel, ConfigDict, Field
from pyrattle_verify import verified, ensures, requires

class Value(BaseModel):
    model_config = ConfigDict(frozen=True)
    n: int = Field(ge=0)

class Error(BaseModel):
    model_config = ConfigDict(frozen=True)
    code: int = Field(gt=0)

class Envelope(BaseModel):
    model_config = ConfigDict(frozen=True)
    value: Value

@verified
@ensures(lambda n, result: isinstance(result, Value) == (n >= 0))
def result_of(n: int) -> Value | Error:
    if n >= 0:
        return Value(n=n)
    return Error(code=1)

@verified
@ensures(lambda item, result: result.value.n == item.value.n)
def nested(item: Envelope) -> Envelope:
    return Envelope(value=Value(n=item.value.n))

@verified
@requires(lambda rows: len(rows)>0)
@requires(lambda rows: all(row.n>=0 for row in rows))
@ensures(lambda result:result>=0)
def first(rows: list[Value]) -> int:
    return rows[0].n
"""


def test_replay_control_and_structures():
    sources = dict(zip(FILES, (CONTROL, RECORDS, MAPS), strict=True))
    text, n = bundle(
        {
            k: (v, [fn.node.name for fn in prepare(ast.parse(v))])
            for k, v in sources.items()
        }
    )
    assert "⊎" in text and "ℤ → Option ℤ" in text and "ℤ → Bool" in text
    assert prove(text, n)["status"] == "proven"
    assert "normal raised = raised" in text
    assert (
        prove(text.replace("normal raised = raised", "normal raised = normal"), n)[
            "status"
        ]
        != "proven"
    )


@pytest.mark.parametrize(
    ("source", "old", "new", "name"),
    [
        (CONTROL, "db.rollback()", "", "explicit_cleanup"),
        (CONTROL, "db.rollback()", "db.commit()", "explicit_cleanup"),
        (CONTROL, 'rollback="rollback"', 'rollback="begin"', "managed_cleanup"),
        (RECORDS, "return Err(1)", "return Err(0)", "classify"),
        (
            RECORDS,
            "case Err(code):\n            return -code",
            "case _:\n            return 0",
            "signed_result",
        ),
        (
            RECORDS,
            "return Order(Address(order.shipping.code))",
            "return Order(Address(0))",
            "copy_order",
        ),
        (
            RECORDS,
            "@requires(lambda items: all(row.quantity >= 0 for row in items))\n",
            "",
            "total_quantity",
        ),
        (MAPS, "@requires(lambda roles, role: role in roles)\n", "", "revoke"),
        (MAPS, " and rank[u] < rank[v]", "", "add_edge"),
        (DYNAMIC, "    if k not in d:\n        return 0\n", "", "lookup"),
        (DYNAMIC, "right.add(k)", "right.discard(k)", "move"),
    ],
)
def test_antt_rejects_mutation(source, old, new, name):
    assert source.count(old) == 1
    report, _ = check_source(source.replace(old, new), wp_only=True, z3_mode="off")
    assert report.get("kind") == "wp_obligation" and "failed_goal" in report, report
    assert report["function"] == name, report


class Session:
    def __init__(self):
        self.tx_open = 0
        self.committed = 0
        self.events = []
        self.suppress = False

    def begin(self):
        self.tx_open = 1
        self.events.append("enter")

    def commit(self):
        self.committed += 1
        self.tx_open = 0
        self.events.append("commit")

    def rollback(self):
        self.tx_open = 0
        self.events.append("rollback")

    @contextmanager
    def transaction(self):
        self.begin()
        try:
            yield
        except Exception:
            self.rollback()
            if not self.suppress:
                raise
        else:
            self.commit()


@pytest.mark.parametrize("mode", ["0", "1"])
def test_runtime_protocol_and_variants(monkeypatch, mode):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    api = runpy.run_path(str(EX / "exceptions_context.py"))
    db = Session()
    assert api["explicit_cleanup"](db, -1) == 0
    assert db.events[-2:] == ["enter", "rollback"] and db.tx_open == 0
    assert api["explicit_cleanup"](db, 8) == 1
    assert db.events[-2:] == ["enter", "commit"] and db.tx_open == 0
    with pytest.raises(api["Cancelled"]):
        api["managed_cleanup"](db, -1)
    assert db.events[-2:] == ["enter", "rollback"] and db.tx_open == 0
    assert api["managed_cleanup"](db, 8) == 1
    assert db.events[-2:] == ["enter", "commit"] and db.tx_open == 0
    assert api["commit_on_return"](db) == 1 and db.tx_open == 0 and db.committed == 3
    db.suppress = True
    with pytest.raises(ContractError, match="suppress"):
        api["managed_cleanup"](db, -1)

    class Eager(Session):
        @override
        def transaction(self):
            self.begin()
            return super().transaction()

    with pytest.raises(ContractError, match="factory"):
        api["managed_cleanup"](Eager(), 1)
    result = runpy.run_path(str(EX / "unions_nested.py"))
    assert result["signed_result"](result["classify"](-1)) == -1
    assert result["or_zero"](result["classify"](5)) == 5
    with pytest.raises(TypeError):
        result["or_zero"](result["Address"](7))
    address = result["Address"](1)
    order = result["Order"](address)
    assert result["copy_order"](order) == order
    object.__setattr__(address, "code", 0)
    with pytest.raises(ValueError):
        result["copy_order"](order)
    assert result["total_quantity"]([result["LineItem"](3)] * 1001) == 3003
    with pytest.raises(TypeError):
        result["total_quantity"]([result["LineItem"](True)])
    maps = runpy.run_path(str(EX / "sets_dicts_graphs.py"))
    stock = {"☀": 7}
    assert maps["reserve"](stock, "☀", 2) == 5 and stock == {"☀": 5}
    with pytest.raises(ContractError):
        maps["reserve"](stock, "?", 2)
    outgoing = set()
    assert maps["add_edge"]({1, 2}, outgoing, {1: 0, 2: 1}, 1, 2) == 1
    assert outgoing == {2}


@pytest.mark.parametrize("source", [DYNAMIC, MODELS])
def test_more_shapes(source, tmp_path, monkeypatch):
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", "0")
    file = tmp_path / "case.py"
    file.write_text(source)
    ns = runpy.run_path(str(file))
    if source == MODELS:
        assert ns["result_of"](-1).code == 1
        assert ns["nested"](ns["Envelope"](value=ns["Value"](n=2))).value.n == 2
        assert ns["first"]([ns["Value"](n=4)]) == 4
        return
    s = {1}
    d = {1: 2}
    with pytest.raises(ContractError):
        ns["move"](s, s, 1)
    with pytest.raises(ContractError):
        ns["copy"](d, d, 1)

    class Derived(set[int]):
        pass

    for value in [Derived(), {True}]:
        with pytest.raises(TypeError):
            ns["move"](value, set(), 1)

    class Mapping(dict[int, int]):
        pass

    for value in [Mapping(), {True: 1}, {1: False}]:
        with pytest.raises(TypeError):
            ns["copy"](value, {}, 1)
    assert ns["lookup"]({}, "missing") == 0
    assert ns["contains"]({"λ"}, "λ") is True


def test_bare_handler_still_rejected():
    report, _ = check_source(
        CONTROL.replace("except Cancelled:", "except:"), wp_only=True
    )
    assert report["status"] != "proven"
    assert any(issue["rule"] == "E722" for issue in report["diagnostics"])
