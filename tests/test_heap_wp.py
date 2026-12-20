"""Replay the polymorphic checker with the pre-existing path proofs intact."""

import re
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
EXPECTED = {
    "state": ["transfer", "record_payment", "default_zero", "push", "replace_last"],
    "resize": ["append_pair", "append_previous"],
    "stack": ["pop_latest", "take_top", "swap_top"],
    "slots": ["update_slot", "last_price"],
    "conditional_state": ["update_price"],
}


@pytest.fixture(scope="module")
def artifacts(tmp_path_factory):
    folder = tmp_path_factory.mktemp("heap")
    output = {}
    for stem, names in EXPECTED.items():
        path = folder / f"{stem}.antt"
        report, _ = check_source(
            (EXAMPLES / f"{stem}.py").read_text(), path, require_ir=True, z3_mode="off"
        )
        assert report["status"] == "proven", report
        assert report["wp_checked"] == names
        text = path.read_text()
        assert text.count("-- Heap WP program for ") == len(names)
        output[stem] = text, report["declarations"]
    return output


@pytest.mark.parametrize(
    "stem,before,after",
    [
        ("stack", "(alias 1 (λ v1.", "(alias 2 (λ v1."),
        ("stack", "(push s0 v1", "(push s0 0"),
        ("stack", "(pop s2 1", "(pop s2 0"),
        ("stack", "(done (v1, s2))", "(done (v1, s))"),
        ("state", "(load s 0 false 0", "(load s 0 false 2"),
        ("state", "(store s 0 false 0", "(store s 0 false 1"),
        ("state", "(push s 0 x1", "(push s 0 (of_nat 0)"),
        ("state", "(optional x0 (done ((of_nat 0)", "(optional x0 (done ((of_nat 1)"),
        ("state", "(get_elem? (s 0) 0)", "(get_elem? (s 0) 1)"),
        ("slots", "(store s0 v1 true (down x1)", "(store s0 v1 true (up x1)"),
        ("slots", "(load s2 1 false (up x1)", "(load s2 1 false 2"),
        ("resize", "(push s0 0 (x1 +", "(push s0 0 (x1 -"),
        ("conditional_state", "(store s 0 false 0", "(store s 0 false 1"),
    ],
)
def test_changed_program_fails(artifacts, stem, before, after):
    text, count = artifacts[stem]
    header, sep, body = text.partition("-- Heap WP program for ")
    assert before in body
    mutant = header + sep + body.replace(before, after)
    report = prove(mutant, count)
    assert report["status"] == "unknown" and "failed_goal" in report, report


@pytest.mark.parametrize(
    "before,after",
    [
        ("(0 <ₙ length (s a)) ×", "(0 ≤ₙ length (s a)) ×"),
        ("n false i = i <ₙ n", "n false i = i ≤ₙ n"),
        ("n true i = (0 <ₙ i)", "n true i = (0 ≤ₙ i)"),
        ("n true i = n -ₙ i", "n true i = i"),
        ("s a ++ (x ∷ [])", "s a"),
        ("take (length (s a) -ₙ 1) (s a)", "s a"),
        ("(k a) p h", "(k (suc a)) p h"),
        ("(f x) p h", "t p h"),
        ("s zero xs (suc j) = s (suc j)", "s zero xs (suc j) = xs"),
        ("s zero xs zero = xs", "s zero xs zero = s zero"),
    ],
)
def test_unsound_rule_fails(artifacts, before, after):
    text, count = artifacts["stack"]
    assert before in text
    report = prove(text.replace(before, after, 1), count)
    assert report["status"] == "unknown" and "failed_goal" in report, report


def test_final_state_cannot_be_replaced_by_entry_state(artifacts):
    text, count = artifacts["state"]
    # Retain the original theorem and drop the final heap only in its motive.
    header, sep, body = text.partition("-- Heap WP for push")
    mutant, n = re.subn(
        r"\((goal\d+) x0 x1\) \(\(omega",
        r"(λ out. \1 x0 x1 (out.0, (λ j. x0))) ((omega",
        body,
        count=1,
    )
    assert n == 1
    report = prove(header + sep + mutant, count)
    assert report["status"] == "unknown" and "failed_goal" in report, report


def test_index_sign_split_rules_out_contradictory_path(artifacts):
    text, count = artifacts["slots"]
    load = "(load s2 1 false (up x1)"
    assert text.count(load) == 2
    # In the first copy the store took the negative branch. The identical
    # read cannot take the nonnegative branch. The second copy is reachable.
    unreachable = text.replace(load, "(load s2 1 false 2", 1)
    assert prove(unreachable, count)["status"] == "proven"
    head, _, tail = text.rpartition(load)
    reachable = head + "(load s2 1 false 2" + tail
    report = prove(reachable, count)
    assert report["status"] == "unknown" and "failed_goal" in report, report


def test_one_soundness_theorem_in_a_mixed_module(tmp_path):
    source = (
        (EXAMPLES / "transfer.py").read_text()
        + "\n"
        + (EXAMPLES / "resize.py").read_text().split("\n", 1)[1]
    )
    path = tmp_path / "Mixed.antt"
    report, _ = check_source(source, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert set(report["wp_checked"]) == {
        "positive_part",
        "transfer",
        "credit",
        "append_pair",
        "append_previous",
    }
    text = path.read_text()
    assert text.count("data goal") == 1
    (sound,) = re.findall(
        r"^(goal\d+) : \{R : Type 0\} → \(c : goal\d+ R\)", text, re.MULTILINE
    )
    for op in ("call", "while", "push", "pop", "store", "optional"):
        assert f"{sound} ({op} " in text
    assert prove(text, report["declarations"])["status"] == "proven"
