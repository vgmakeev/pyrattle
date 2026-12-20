"""Contracts alone cannot detect a wrong return that also meets the contract."""

import ast
from dataclasses import replace
from pathlib import Path

import pytest

from pyrattle_verify import python_ir as ir
from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import lower
from pyrattle_verify.symbolic import analyze

EX = Path(__file__).resolve().parents[1] / "examples"
SOURCE = """from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def nonnegative(x: int) -> int:
    if x > 0:
        return 1
    return 0
"""


def test_strict_artifact_replays_source_equality(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, z3_mode="off", require_ir=True)
    assert report["translation_checked"] == ["nonnegative"]
    text = path.read_text()
    count = report["declarations"]
    assert prove(text, count)["status"] == "proven"
    damaged = text.replace(
        "let translation : (cond (ltb (of_nat 0) x0)",
        "let translation : (cond (ltb x0 (of_nat 0))",
    )
    assert damaged != text
    assert prove(damaged, count)["status"] == "unknown"


@pytest.mark.parametrize("mutation", ["branch", "constant", "arms"])
def test_regenerated_goals_for_wrong_ir_are_insufficient(mutation):
    (fn,) = lower(ast.parse(SOURCE))
    branch, tail = fn.body
    assert isinstance(branch, ir.Branch) and isinstance(branch.test, ir.Compare)
    assert isinstance(tail, ir.Return)
    if mutation == "branch":
        branch = replace(branch, test=replace(branch.test, op=ast.GtE))
    elif mutation == "constant":
        tail = replace(tail, value=2)
    else:
        branch, tail = replace(branch, yes=(tail,)), branch.yes[0]
    wrong = replace(fn, body=(branch, tail))
    # Both versions satisfy the intentionally weak contract. All symbolic
    # goals are regenerated from the faulty IR so only the source check differs.
    synthetic = replace(wrong, source_expression=None)
    baseline = verify(analyze((synthetic,)), z3_mode="off", require_ir=True)
    assert baseline["status"] == "proven" and not baseline["translation_checked"]
    result = verify(analyze((wrong,)), z3_mode="off", require_ir=True)
    assert result["status"] == "unknown" and result["stage"] == "ir", result


def test_changed_translation_cannot_opt_out_by_inserting_an_unsupported_instruction():
    (fn,) = lower(ast.parse(SOURCE))
    loop = lower(ast.parse((EX / "loops.py").read_text()))[0]
    wrong = replace(loop, source_expression=fn.source_expression)
    report = verify(analyze((wrong,)), z3_mode="off", require_ir=True)
    assert report["status"] == "unsupported" and report["stage"] == "translation"


def test_modular_calls_and_partial_coverage_are_explicit():
    report, _ = check_source(
        (EX / "balance.py").read_text(), require_ir=True, z3_mode="off"
    )
    assert report["ir_checked"] == ["withdraw", "try_payment"]
    assert report["translation_checked"] == ["withdraw", "try_payment"]
    report, _ = check_source(
        (EX / "transfer.py").read_text(), require_ir=True, z3_mode="off"
    )
    assert report["translation_checked"] == ["positive_part"]
    report, _ = check_source(
        (EX / "pricing.py").read_text(), require_ir=True, z3_mode="off"
    )
    assert report["translation_checked"] == ["pair_price", "confirmed_discount"]


def test_sequential_updates_and_conditional_return():
    source = """from pyrattle_verify import ensures
@ensures(lambda result: result >= 0)
def absolute(x: int, y: int) -> int:
    z: int = x
    z -= y
    if z != 0:
        z += 1
    return -z if z < 0 else z
"""
    report, _ = check_source(source, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["translation_checked"] == ["absolute"]


def test_permuting_arguments_breaks_translation_even_for_a_weak_contract():
    source = """from pyrattle_verify import ensures
@ensures(lambda x,y,result: result==x-y)
def difference(x:int,y:int)->int:
    return x-y

@ensures(lambda result: result==result)
def caller(a:int,b:int)->int:
    return difference(b,a)
"""
    callee, caller = lower(ast.parse(source))
    (ret,) = caller.body
    assert isinstance(ret, ir.Return) and isinstance(ret.value, ir.Call)
    wrong = replace(ret.value, args=ret.value.args[::-1])
    changed = replace(caller, body=(replace(ret, value=wrong),))
    result = verify(analyze((callee, changed)), z3_mode="off", require_ir=True)
    assert result["status"] == "unknown" and result["stage"] == "ir", result


@pytest.mark.parametrize(
    ("example", "names"),
    [
        ("batches", ["triple", "available", "spread"]),
        ("shipping", ["delivery_fee"]),
        ("stack", ["pop_latest"]),
        ("slots", ["last_price"]),
        ("local_total", ["add", "price"]),
    ],
)
def test_more_integer_source_certificates(example, names):
    report, _ = check_source(
        (EX / f"{example}.py").read_text(), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven", report
    assert report["translation_checked"] == names


def test_iteration_snapshots_and_else():
    source = """from pyrattle_verify import ensures
@ensures(lambda result: result==result)
def f(x:int, y:int)->int:
    total = 0
    for item in [x, y]:
        y = 0
        if item < 0:
            break
        total += item
    else:
        total += 1
    return total
"""
    report, _ = check_source(source, z3_mode="off", require_ir=True)
    assert report["status"] == "proven" and report["translation_checked"] == ["f"], (
        report
    )


@pytest.mark.parametrize(
    ("source", "before", "after"),
    [
        ("shipping", "subtotal >= 100", "subtotal > 100"),
        ("shipping", "case 1 | 2", "case 1 | 3"),
        ("batches", "if stock < 0", "if stock <= 0"),
        ("batches", "break", "continue"),
        ("slots", "0 < price <= 100", "0 < price <= 99"),
    ],
)
def test_wrong_translation_can_still_satisfy_bounds(source, before, after):
    text = (EX / f"{source}.py").read_text()
    original = lower(ast.parse(text))
    changed = lower(ast.parse(text.replace(before, after)))
    # Both modules satisfy the same bounds. Reattach the original AST
    # metadata to the faulty IR and regenerate all its ordinary path proofs.
    assert (
        verify(analyze(changed), z3_mode="off", require_ir=True)["status"] == "proven"
    )
    wrong = tuple(
        replace(b, source_expression=a.source_expression)
        for a, b in zip(original, changed, strict=True)
    )
    report = verify(analyze(wrong), z3_mode="off", require_ir=True)
    assert report["status"] == "unknown" and report["stage"] == "ir", report


def test_conditional_pop_evaluates_each_alternative_from_the_same_stack():
    source = """from pyrattle_verify import ensures
@ensures(lambda result: result == result)
def choose(x:int,y:int)->int:
    items = [x,y]
    alias = items
    return alias.pop() if x > 0 else items.pop()
"""
    report, _ = check_source(source, z3_mode="off", require_ir=True)
    assert report["status"] == "proven" and report["translation_checked"] == [
        "choose"
    ], report
