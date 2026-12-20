"""Mutate the emitted IR while leaving the earlier path certificates intact."""

import re
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
PROGRAMS = {
    "effects": {"book", "book_twice"},
    "conditional_calls": {"choose", "log_offer"},
    "cascade": {"forward", "choose"},
    "stack_calls": {"swap_top"},
    "local_total": {"price"},
    "pop_index": {"take_and_sum", "remove_at"},
    "nested": {"pack"},
    "packing": {"pack_pairs"},
    "quantity": {"take_one"},
    "payment": {"can_confirm", "confirm_response"},
}


@pytest.fixture(scope="module")
def artifacts(tmp_path_factory):
    folder = tmp_path_factory.mktemp("calls")
    output = {}
    for stem, names in PROGRAMS.items():
        path = folder / f"{stem}.antt"
        report, _ = check_source(
            (EXAMPLES / f"{stem}.py").read_text(), path, require_ir=True, z3_mode="off"
        )
        assert report["status"] == "proven", report
        assert names <= set(report["wp_checked"])
        output[stem] = path.read_text(), report["declarations"]
    return output


@pytest.mark.parametrize(
    "stem,caller,before",
    [
        (
            "conditional_calls",
            "choose",
            "((get_or (out.1 0) 1 (of_nat 0)) ≡ (get_or x0 1 (of_nat 0)))",
        ),
        (
            "effects",
            "book",
            "((get_or (out.1 0) 0 (of_nat 0)) ≡ ((get_or x0 0 (of_nat 0)) + x1))",
        ),
    ],
)
def test_weaker_post_reproves_callee_but_breaks_caller(artifacts, stem, caller, before):
    text, count = artifacts[stem]
    prefix, sep, rest = text.partition(f"-- Heap WP program for {caller}\n")
    assert sep and prefix.count(before) == 1
    result = prove(prefix.replace(before, "(x1 ≡ x1)") + sep + rest, count)
    assert result["status"] == "unknown", result
    goals = re.findall(rf"-- Heap WP for {caller}\ngoal(\d+) :", rest)
    assert str(result["failed_goal"]) in goals, result


@pytest.mark.parametrize(
    "stem,marker,before,after",
    [
        ("conditional_calls", "program for log_offer", "s 1 (v0.1 0)", "s 0 (v0.1 0)"),
        ("effects", "program for book\n", "1 (v2.1 0)", "0 (v2.1 0)"),
        ("pop_index", "xs i = ", "take i xs ++ drop", "take (suc i) xs ++ drop"),
        ("pop_index", "xs i = ", "drop (suc i) xs", "drop i xs"),
        (
            "pop_index",
            "program for remove_at",
            "false (up (x1 - (of_nat 1)))",
            "false 3",
        ),
        ("pop_index", "program for take_and_sum", "true (down x2)", "true 0"),
        ("nested", "-- WP inner loop", "inner.1 + inner.0", "inner.1 + inner.1"),
        ("nested", "-- WP inner loop", "(λ inner. inner.0)", "(λ inner. (of_nat 1))"),
        ("packing", "-- WP inner loop", "inner.1 + (of_nat 2)", "inner.1 + (of_nat 1)"),
        ("quantity", "program for take_one", "(of_nat 0) < x0", "(of_nat 0) ≤ x0"),
        ("payment", "program for can_confirm", "(eqb x3 x1)", "(eqb x3 x3)"),
        ("payment", "program for can_confirm", "(done true)", "(done false)"),
        ("payment", "(call Bool", "x0 x1 x2 x3 x4))", "x0 x1 x2 x1 x4))"),
    ],
)
def test_invalid_transition_or_assumption(artifacts, stem, marker, before, after):
    text, count = artifacts[stem]
    prefix, sep, rest = text.partition(marker)
    assert sep and before in rest
    result = prove(prefix + sep + rest.replace(before, after), count)
    assert result["status"] == "unknown" and "failed_goal" in result, result


def test_guarded_post_after_a_write_and_read(tmp_path):
    # The caller needs both the latest heap and the value read from it.
    source = """
from pyrattle_verify import ensures, requires

@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == items[0])
@ensures(lambda amount, result: not (amount > 0) or result == amount)
def offer(items: list[int], amount: int) -> int:
    if amount > 0:
        items[0] = amount
    return items[0]

@requires(lambda items: len(items) == 2)
@requires(lambda amount: amount > 0)
@ensures(lambda amount, result: result == amount)
def choose(items: list[int], amount: int) -> int:
    items[0] = amount
    value = items[0]
    return offer(items, value)
"""
    path = tmp_path / "guarded.antt"
    report, _ = check_source(source, path, require_ir=True, z3_mode="off")
    assert report.get("wp_checked") == ["offer", "choose"], report
    text = path.read_text()
    before = "((out.0 ≡ x1))"
    assert text.count(before) == 2
    result = prove(text.replace(before, "((out.0 ≡ out.0))", 1), report["declarations"])
    assert result["status"] == "unknown" and "failed_goal" in result, result


def test_removing_pop_bounds_breaks_the_general_soundness_rule(artifacts):
    text, count = artifacts["pop_index"]
    # The continuation still needs an in-range normalized index. Removing
    # the signed precondition must already fail at sound, before any example.
    marker = "(remove s a b i k) p = "
    prefix, sep, rest = text.partition(marker)
    valid, tail = rest.split(" ×", 1)
    assert sep and valid.endswith("(length (s a)) b i")
    sound = re.search(r"goal(\d+) \(remove s a b i k\) p h =", tail)
    assert sound
    result = prove(prefix + sep + "(true ≡ true) ×" + tail, count)
    assert result["status"] == "unknown", result
    assert result["failed_goal"] == int(sound[1]), result
