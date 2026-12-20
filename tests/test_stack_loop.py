"""A list read must refer to the live stack, including after temporary pushes."""

import ast
import runpy
from dataclasses import replace
from pathlib import Path

import pytest

from pyrattle_verify import python_ir as ir
from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import lower, translate
from pyrattle_verify.loop_audit import audit_loops
from pyrattle_verify.symbolic import analyze

EXAMPLE = Path(__file__).resolve().parents[1] / "examples" / "stack_loop.py"
SOURCE = EXAMPLE.read_text()


def test_stack_transition_artifact_and_cpython(tmp_path):
    path = tmp_path / "Stack.antt"
    report, _ = check_source(SOURCE, path, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    names = ["climb", "raise_top", "check_removals"]
    assert report["ir_checked"] == report["stack_step_checked"] == names
    assert report["while_translation"] == dict.fromkeys(names, "matched")
    assert report["translation_checked"] == []
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for before, after in [
        ("(v0 - (of_nat 1)) v2 v3 (of_nat 0)", "(v0 - (of_nat 1)) v3 v2 (of_nat 0)"),
        ("let stackStep1 : v2 ≡ v2", "let stackStep1 : v1 ≡ v2"),
        ("((of_nat 1) ≤ v0)).", "((of_nat 2) ≤ v0))."),
    ]:
        changed = proof.replace(before, after, 1)
        assert changed != proof
        assert prove(changed, report["declarations"])["status"] == "unknown"
    api = runpy.run_path(str(EXAMPLE))
    for n in (0, 1, 2, 17, 1000):
        for items in ([5], [-7, 2, 0, 5], list(range(20))):
            before = items.copy()
            assert api["raise_top"](items, n) == before[-1] + n
            assert items == [*before[:-1], before[-1] + n]
            assert api["climb"](before[-1], n) == before[-1] + n
        data = [n, -2, 4]
        assert api["check_removals"](data) == 0 and not data


def test_wrong_step_meets_weak_contract_but_fails_source_equality():
    source = """from pyrattle_verify import invariant, decreases, requires, ensures
@requires(lambda n: n >= 0)
@ensures(lambda result: result == result)
def step(n: int) -> int:
    data = [0]
    left = n
    while left > 0:
        invariant(left >= 0 and len(data) >= 1)
        decreases(left)
        data.append(left)
        left -= 1
    return data[-1]
"""
    (fn,) = lower(ast.parse(source))
    *prefix, loop, tail = fn.body
    assert isinstance(loop, ir.Loop)
    append, update = loop.body
    wrong = replace(loop, body=(replace(append, value=0), update))
    bad = replace(fn, body=(*prefix, wrong, tail))
    baseline = verify(
        analyze((replace(bad, source_step=None),)), z3_mode="off", require_ir=True
    )
    assert baseline["status"] == "proven" and baseline["stack_step_checked"] == []
    report = verify(analyze((bad,)), z3_mode="off", require_ir=True)
    assert report["status"] == "unknown" and report["stage"] == "ir", report


def test_changed_pop_destination_is_detected_before_proving():
    tree = ast.parse(SOURCE)
    _, fn, _ = lower(tree)
    *prefix, loop, tail = fn.body
    assert isinstance(loop, ir.Loop)
    pop, *steps = loop.body
    wrong = replace(loop, body=(replace(pop, target="left"), *steps))
    assert isinstance(tree.body[2], ast.FunctionDef)
    with pytest.raises(ValueError, match="while translation"):
        audit_loops(tree.body[2], replace(fn, body=(*prefix, wrong, tail)))


@pytest.mark.parametrize(
    "before,after,i",
    [
        ("len(items) >= 1", "len(items) >= 0", 1),
        ("value + 1", "value + 2", 1),
        ("balance += items[-1]", "balance += items[-2]", 2),
        ("return balance", "return items[-1]", 2),
        ("data = [seed]", "data = []", 0),
        ("return data[-1]", "return data[-2]", 0),
    ],
)
def test_padding_cannot_supply_a_missing_value(before, after, i):
    fn = translate(ast.parse(SOURCE.replace(before, after, 1)))[i]
    report = verify([fn], z3_mode="off", require_ir=True)
    assert report["status"] in ("unknown", "disproven"), report


def test_unbounded_pop_cannot_guess_the_next_element():
    with pytest.raises(ValueError, match="shrinking stack"):
        translate(ast.parse(SOURCE.replace("len(items) == 3", "len(items) >= 3")))


def test_temporary_push_preserves_the_old_top_on_each_path():
    source = """from pyrattle_verify import invariant, decreases, requires, ensures
@requires(lambda count: count >= 0)
@ensures(lambda result,seed: result == seed)
def balanced(seed:int,count:int)->int:
    data = [seed]
    left = count
    current = 0
    while left > 0:
        invariant(left >= 0 and data[-1] == seed and len(data) == 1)
        decreases(left)
        if left > 2:
            data.append(data[-1] + 1)
            current = data.pop()
        else:
            current = data.pop()
            data.append(current)
        left -= 1
    return data[-1]
"""
    fn = translate(ast.parse(source))[0]
    report = verify([fn], z3_mode="off", require_ir=True)
    assert report["status"] == "proven" and report["stack_step_checked"] == [], report
    for mutation in ("data.append(current + 1)", "data.append(data[-1])"):
        fn = translate(ast.parse(source.replace("data.append(current)", mutation)))[0]
        report = verify([fn], z3_mode="off", require_ir=True)
        assert report["status"] in ("disproven", "unknown"), report


def test_projected_steps_follow_python_across_push_and_pop_orders():
    """Compare the live register window and each observed pop with a Python list."""
    from itertools import product

    from pyrattle_verify.length_loops import LENGTH, project
    from pyrattle_verify.stack_window import slot
    from pyrattle_verify.values import constant, number

    def apply(steps, state):
        for step in steps:
            if isinstance(step, ir.Assign):
                state[step.name] = constant(
                    number(step.value, dict(state)).evaluate({})
                )

    for mask in product([False, True], repeat=5):
        operations = [
            f"data.append({100 + i})" if push else f"r{i} = data.pop()"
            for i, push in enumerate(mask)
        ]
        initialization = "\n    ".join(f"r{i} = 0" for i in range(5))
        body = "\n        ".join(operations)
        source = f"""from pyrattle_verify import ensures, invariant, decreases
@ensures(lambda result: result == result)
def move(n:int)->int:
    data = [1, 2, 3, 4, 5, 6]
    {initialization}
    left = n
    while left > 0:
        invariant(left >= 0)
        decreases(left)
        {body}
        left -= 1
    return data[-1]
"""
        (fn,) = lower(ast.parse(source))
        *setup, loop, _ = project(fn).body
        assert isinstance(loop, ir.Loop)
        state = {"n": constant(12)}

        apply(setup, state)
        data = list(range(1, 7))
        for _ in range(12):
            if len(data) < mask.count(False):
                break
            apply(loop.body, state)
            for i, push in enumerate(mask):
                if push:
                    data.append(100 + i)
                else:
                    assert state[f"r{i}"].evaluate({}) == data.pop()
            assert state[LENGTH].evaluate({}) == len(data)
            if data:
                assert state[slot(1)].evaluate({}) == data[-1]
