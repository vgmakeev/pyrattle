"""Prove client code for all conforming adapters and exercise concrete ones."""

import ast
import importlib
import json
import runpy
from pathlib import Path
from typing import override

import pytest

from pyrattle_verify import ContractError, VerificationError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.cli import main
from pyrattle_verify.standalone import module, prepare

EX = Path(__file__).resolve().parents[1] / "examples"
PORT = (EX / "framework_boundaries.py").read_text()
DIV = (EX / "arithmetic_divmod.py").read_text()
SHIELD = (EX / "safety_shield.py").read_text()


def rejected(source, name):
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["ty"] == report["ruff"] == "passed"
    assert report["status"] == "unknown" and "failed_goal" in report, report
    assert report["kind"] == "wp_obligation" and report["function"] == name


@pytest.mark.parametrize(
    "before,after,name",
    [
        (
            "port.commit_tx()\n    port.notify_webhook(amount)",
            "port.notify_webhook(amount)\n    port.commit_tx()",
            "settle_and_notify",
        ),
        ("    port.commit_tx()\n", "", "settle_and_notify"),
        ("    port.begin_tx()\n", "", "settle_and_notify"),
        (
            "    port.commit_tx()\n    port.notify_webhook(amount)\n",
            "",
            "settle_and_notify",
        ),
        (
            "self.tx_open == 0\n            and self.ledger == old_self.ledger",
            "self.ledger == old_self.ledger",
            "settle_and_notify",
        ),
        ("    order.confirm()\n", "", "pay_order"),
        (
            "self.status == 1 and self.amount == old_self.amount",
            "self.status == 3 and self.amount == old_self.amount",
            "pay_order",
        ),
        ("    @ensures(lambda result: result is None or result >= 0)\n", "", "charge"),
        ("available=0, approved=0", "available=0, approved=2", "charge"),
        (
            "available_after(balance, request.amount)",
            "available_after(balance, request.amount + 1)",
            "charge",
        ),
    ],
)
def test_client_mutations(before, after, name):
    assert before in PORT
    rejected(PORT.replace(before, after, 1), name)


def test_optional_protection_survives_removal_of_type_gate():
    mutation = PORT.replace(
        "    if balance is None:\n        return ChargeResponse(available=0, approved=0)\n",
        "",
    )
    assert mutation != PORT
    typed, _ = check_source(mutation, wp_only=True, z3_mode="off")
    assert typed["stage"] == "ty" and typed["status"] == "unsupported"
    # Deliberately test the IR separately so the expected ty failure cannot
    # mask an unchecked projection of the optional integer.
    proof, n, _ = module(prepare(ast.parse(mutation)))
    report = prove(proof, n)
    assert report["status"] == "unknown" and "failed_goal" in report


@pytest.mark.parametrize(
    "before,after",
    [
        ("return remaining_percent(used)", "return remaining_percent(used + 1)"),
        (
            "return transfer_between(src, dst, amount)",
            "return transfer_between(src, src, amount)",
        ),
        (
            "return transfer_between(src, dst, amount)",
            "return transfer_between(src, dst, amount + 1)",
        ),
    ],
)
def test_modular_call_requires_bounds_and_disjointness(before, after):
    assert before in SHIELD
    rejected(
        SHIELD.replace(before, after),
        "available_percent" if "percent" in before else "move_funds",
    )


@pytest.mark.parametrize("operator", ["//", "%"])
def test_division_rejects_unproven_positive_divisor(operator):
    source = f"""from pyrattle_verify import ensures, requires
@requires(lambda b: b >= 0)
@ensures(lambda result: result == result)
def quotient(a: int, b: int) -> int:
    return a {operator} b
"""
    rejected(source, "quotient")
    safe = source.replace("b >= 0", "b > 0")
    assert check_source(safe, wp_only=True, z3_mode="off")[0]["status"] == "proven"


@pytest.mark.parametrize(
    "old,new,name",
    [
        ("== total", "== total + 1", "split_bill"),
        ("total // people", "total % people", "split_bill"),
        ("2 * result <= n", "3 * result <= n", "half_floor"),
        ("25 // 10000", "25000 // 10000", "fee_bps"),
    ],
)
def test_division_laws_are_obligations(old, new, name):
    assert old in DIV
    rejected(DIV.replace(old, new, 1), name)


def test_standalone_carries_laws_and_fresh_kernel_checks(tmp_path):
    for label, source in [("ports", PORT), ("division", DIV)]:
        target = tmp_path / f"{label}.antt"
        report, _ = check_source(source, target, wp_only=True, z3_mode="off")
        assert report["status"] == "proven" and not report["obligations"]
        proof = target.read_text()
        assert prove(proof, report["declarations"])["status"] == "proven"
        if label == "ports":
            assert set(report["protocols"]) == {"Repo", "Order", "Settlement"}
            assert "call (Option ℤ × ℤ)" in proof and "law0" in proof
            bad = proof.replace("(law0 ", "(law1 ", 1)
        else:
            assert proof.count("-- Euclidean division") == 1
            bad = proof.replace("mul-div-add-mod a b", "mul-div-add-mod b a")
        assert bad != proof and "failed_goal" in prove(bad, report["declarations"])


class Transaction:
    def __init__(self):
        self.tx_open = 0
        self.ledger = 100
        self.http_calls = 0
        self.log = []

    def begin_tx(self):
        self.tx_open = 1
        self.log.append("open")

    def record_debit(self, amount):
        assert self.tx_open == 1
        self.ledger -= amount
        self.log.append("debit")

    def commit_tx(self):
        self.tx_open = 0
        self.log.append("commit")

    def notify_webhook(self, amount):
        assert self.tx_open == 0
        self.http_calls += 1
        self.log.append(("notify", amount))


@pytest.fixture(scope="module")
def api():
    return runpy.run_path(str(EX / "framework_boundaries.py"))


def test_effect_order_and_runtime_boundary(api):
    settle = api["settle_and_notify"]
    tx = Transaction()
    assert settle(tx, 30) == 70
    assert tx.log == ["open", "debit", "commit", ("notify", 30)]
    with pytest.raises(ContractError):
        settle(tx, 71)
    assert tx.ledger == 70 and tx.http_calls == 1

    class Broken(Transaction):
        @override
        def commit_tx(self):
            pass

    broken = Broken()
    with pytest.raises(ContractError, match="commit_tx"):
        settle(broken, 7)
    assert broken.http_calls == 0
    with pytest.raises(TypeError):
        settle(object(), 1)


def test_http_request_response(api):
    class Repo:
        reads = 0

        def __init__(self, balance):
            self.balance = balance

        def get_balance(self, account):
            assert account == 9
            self.reads += 1
            return self.balance

    request = api["ChargeRequest"](account=9, amount=12)
    for value, available, approved in [
        (None, 0, 0),
        (4, 4, 0),
        (12, 0, 1),
        (40, 28, 1),
    ]:
        repo = Repo(value)
        result = api["charge"](request, repo)
        assert result == api["ChargeResponse"](available=available, approved=approved)
        assert repo.reads == 1
    with pytest.raises(ContractError):
        api["charge"](request, Repo(-1))
    with pytest.raises(TypeError):
        api["charge"](request, Repo(True))


def test_state_transition(api):
    class Order:
        status = 0
        amount = 17

        def confirm(self):
            self.status = 1

        def pay(self):
            assert self.status == 1
            self.status = 2
            return self.amount

    order = Order()
    assert api["pay_order"](order) == 17 and order.status == 2
    with pytest.raises(ContractError):
        api["pay_order"](order)


def test_python_divmod_and_checked_calls():
    arith = runpy.run_path(str(EX / "arithmetic_divmod.py"))
    for a in (0, 1, 3, 9999, 10**40 + 57):
        for b in (1, 3, 11, 10001):
            assert arith["split_bill"](a, b) == divmod(a, b)[0]
        assert arith["half_floor"](a) == a // 2
        assert arith["fee_bps"](a) == a * 25 // 10000
    with pytest.raises(ContractError):
        arith["split_bill"](1, 0)
    shield = runpy.run_path(str(EX / "safety_shield.py"))
    a, b = [10], [3]
    assert shield["move_funds"](a, b, 4) == 7 and a == [6] and b == [7]
    with pytest.raises(ContractError):
        shield["move_funds"](a, a, 1)
    assert shield["available_percent"](13) == 87


CLIENT = """from typing import Annotated
from pydantic import Field
from pyrattle_verify import verified, requires, ensures
from .rules import transfer_between, remaining_percent

@verified
def remaining(used: Annotated[int, Field(ge=0,le=100)]) -> Annotated[int, Field(ge=0)]:
    return remaining_percent(used)

@verified
@requires(lambda a,n: a[0]>=n)
@ensures(lambda b,result: b[0]==result)
def move(a: Annotated[list[int], Field(min_length=1)], b: Annotated[list[int], Field(min_length=1)], n: Annotated[int, Field(gt=0)]) -> int:
    return transfer_between(a,b,n)
"""


def test_sibling_replayed_in_caller_and_guarded_at_runtime(
    tmp_path, monkeypatch, capsys
):
    pkg = tmp_path / "linked_rules"
    pkg.mkdir()
    (pkg / "__init__.py").touch()
    rules = pkg / "rules.py"
    rules.write_text(SHIELD)
    client = pkg / "clients.py"
    client.write_text(CLIENT)
    command = ["check", str(client), "--json", "--z3", "off"]
    assert main([*command, "--wp-only"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["linked_wp"] == ["remaining_percent", "transfer_between"]
    assert set(report["wp_checked"]) == {"remaining", "move"}
    monkeypatch.syspath_prepend(str(tmp_path))
    mod = importlib.import_module("linked_rules.clients")
    assert mod.remaining(3) == 97 and mod.move([5], [8], 2) == 10
    monkeypatch.setattr(mod, "remaining_percent", lambda x: 999)
    with pytest.raises(VerificationError, match="remaining_percent"):
        mod.remaining(5)
    rules.write_text(SHIELD.replace("100 - used", "101 - used"))
    assert main(command) == 2
    rejected = json.loads(capsys.readouterr().out)
    assert rejected["function"] == "remaining_percent" and "failed_goal" in rejected


def test_sibling_alias_fails_separation(tmp_path, capsys):
    (tmp_path / "rules.py").write_text(SHIELD)
    client = tmp_path / "clients.py"
    client.write_text(
        CLIENT.replace("transfer_between(a,b,n)", "transfer_between(a,a,n)")
    )
    assert main(["check", str(client), "--wp-only", "--json"]) == 2
    failure = json.loads(capsys.readouterr().out)
    assert failure["function"] == "move" and failure["kind"] == "wp_obligation"
