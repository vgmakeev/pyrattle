"""Replay the heap WP declarations with no path theorems in scope."""

import ast
import re
from pathlib import Path

import pytest

from pyrattle_verify.backend import generate, prove
from pyrattle_verify.certificates import _IMPORTS
from pyrattle_verify.frontend import translate
from pyrattle_verify.scalar_wp import append

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
PROGRAMS = {
    "collections_total": ("basket_total", "double_total"),
    "cell_loop": ("credit_each", "shift", "drain"),
    "index_loop": ("credit_slot", "sum_nonnegative"),
    "resize_loop": ("extend_by", "empty", "build"),
    "stack_loop": ("climb", "raise_top", "check_removals"),
}


@pytest.fixture(scope="module")
def programs():
    artifacts = {}
    for stem, names in PROGRAMS.items():
        source = (EXAMPLES / f"{stem}.py").read_text()
        functions = {f.node.name: f for f in translate(ast.parse(source))}
        for name in names:
            fn = functions[name]
            fn.goals.clear()
            blocks = []
            checked, imports = append(blocks, [fn], 0, [name])
            assert checked == [name]
            text = (
                imports
                + _IMPORTS
                + "\n"
                + generate([])
                + "\n"
                + "\n\n".join(blocks)
                + "\n"
            )
            artifacts[name] = text, len(blocks)
    return artifacts


@pytest.mark.parametrize("name", [n for names in PROGRAMS.values() for n in names])
def test_independent_heap_wp(programs, name):
    text, count = programs[name]
    assert text.count("data goal") == 1
    assert f"-- Heap WP program for {name}\n" in text
    if name not in PROGRAMS["collections_total"]:
        assert "(while " in text.partition(f"-- Heap WP program for {name}\n")[2]
    result = prove(text, count)
    assert result["status"] == "proven", result


@pytest.mark.parametrize(
    "name,before,after",
    [
        ("basket_total", "load s 0 false 2", "load s 0 false 1"),
        ("double_total", "v2 * (of_nat 2)", "v2 * (of_nat 3)"),
        ("credit_each", "store u3.0 v0 true 2", "store u3.0 v0 true 1"),
        ("shift", "store s6 0 false 1", "store s6 0 false 0"),
        ("drain", "ltb (of_nat 0)", "leb (of_nat 0)"),
        ("credit_slot", "(x1 < (of_nat 2))", "(x1 ≤ (of_nat 2))"),
        ("credit_slot", "(of_nat 2)) ≤ x1", "(of_nat 3)) ≤ x1"),
        ("credit_slot", "store u6.0 0 true (down x1)", "store u6.0 0 true 3"),
        ("sum_nonnegative", "false (up (u3.2 - (of_nat 1)))", "false (up u3.2)"),
        ("extend_by", "push u3.0 v0", "push u3.0 1"),
        ("extend_by", "(length (u3.0 0))) + u3.1", "(length (u3.0 0))) - u3.1"),
        # The guard establishes nonemptiness of cell zero only.
        ("empty", "pop u2.0 0", "pop u2.0 1"),
        ("build", "(λ u2. u2.1)", "(λ u2. (of_nat 1))"),
        ("climb", "≡ (x0 + x1)", "≡ (x0 - x1)"),
        ("raise_top", "pop u5.0 v0", "pop u5.0 1"),
        ("raise_top", "push s6 0 (v6 +", "push s6 0 (v6 -"),
        ("check_removals", "load u2.0 0 true 1", "load u2.0 0 true 2"),
    ],
)
def test_bad_body_guard_or_contract_fails_at_theorem(programs, name, before, after):
    text, count = programs[name]
    prefix, sep, body = text.partition(f"-- Heap WP program for {name}\n")
    assert sep and before in body
    mutant = prefix + sep + body.replace(before, after, 1)
    result = prove(mutant, count)
    assert result["status"] == "unknown", result
    goals = re.findall(rf"-- Heap WP for {name}\ngoal(\d+) :", text)
    assert str(result["failed_goal"]) in goals, result


def test_step_cannot_skip_its_own_wp(programs):
    text, count = programs["empty"]
    broken, changes = re.subn(
        r"(?<=true → )goal\d+ \(step u\) \(λ z\. inv z × \(m z < m u\)\)",
        "inv u",
        text,
    )
    assert changes == 1
    sound = re.search(r"goal(\d+) \(while S s b step inv m k\) p h =", text)
    assert sound
    result = prove(broken, count)
    assert result["status"] == "unknown" and result["failed_goal"] == int(sound[1]), (
        result
    )
