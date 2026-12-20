"""AnTT computes the precondition and checks its implication for all IR terms."""

from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


@pytest.fixture(scope="module")
def distance(tmp_path_factory):
    path = tmp_path_factory.mktemp("wp") / "Proof.antt"
    report, _ = check_source(
        (EXAMPLES / "distance.py").read_text(), path, require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven" and report["wp_checked"] == ["distance"], report
    return path.read_text(), report["declarations"]


@pytest.mark.parametrize(
    "before,after",
    [
        ("cond b (goal11 t) (goal11 f)", "cond b (goal11 f) (goal11 t)"),
        ("(b ≡ false → goal12 f p)", "(b ≡ false → goal12 t p)"),
        (
            "goal12 (assign x k) p = goal12 (k x) p",
            "goal12 (assign x k) p = goal12 (k (of_nat 0)) p",
        ),
        ("(assign (x0 - x1)", "(assign (x1 - x0)"),
        ("(branch (ltb a0", "(branch (leb a0"),
    ],
)
def test_changed_semantics_rule_or_program_fails(distance, before, after):
    proof, count = distance
    damaged = proof.replace(before, after, 1)
    assert damaged != proof
    report = prove(damaged, count)
    assert report["status"] == "unknown" and "failed_goal" in report, report


def test_short_circuit_and_multiple_posts_share_one_rule(tmp_path):
    path = tmp_path / "Proof.antt"
    report, _ = check_source(
        (EXAMPLES / "pricing.py").read_text(), path, require_ir=True, z3_mode="off"
    )
    assert report["wp_checked"] == ["pair_price", "confirmed_discount"]
    text = path.read_text()
    assert text.count("-- Pure scalar IR") == 1
    assert text.count("-- WP for confirmed_discount") == 2
    assert prove(text, report["declarations"])["status"] == "proven"


def test_modular_call_and_mutable_stack_both_have_wp_proofs():
    for stem, expected in (
        ("balance", ["withdraw", "try_payment"]),
        ("stack_loop", ["climb", "raise_top", "check_removals"]),
    ):
        report, _ = check_source(
            (EXAMPLES / f"{stem}.py").read_text(), require_ir=True, z3_mode="off"
        )
        assert report["status"] == "proven" and report["wp_checked"] == expected, report


@pytest.fixture(scope="module")
def transfer(tmp_path_factory):
    path = tmp_path_factory.mktemp("call_loop") / "Proof.antt"
    report, _ = check_source(
        (EXAMPLES / "transfer.py").read_text(), path, require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven", report
    assert report["wp_checked"] == ["positive_part", "transfer", "credit"]
    assert report["translation_checked"] == ["positive_part"]
    return path.read_text(), report["declarations"]


@pytest.mark.parametrize(
    "before,after",
    [
        # All mutants touch only the new checker, leaving the old path proofs intact.
        ("(u.0 + (of_nat 1))", "(u.0 + (of_nat 2))"),
        ("((u.0 + u.1) ≡ (x0 + x1))", "((u.0 + u.1) ≡ x0)"),
        ("(λ u. u.1) (λ u. (done u.0))", "(λ u. (of_nat 1)) (λ u. (done u.0))"),
        ("(ltb (of_nat 0) u.1)", "(leb (of_nat 0) u.1)"),
        ("(((of_nat 0) ≤ w0)) (λ w1.", "((w0 ≤ w0)) (λ w1."),
        ("(h.2 v (h.1 h.0))", "(h.2 (of_nat 0) (h.1 h.0))"),
        ("(h.4 u hu no)", "(h.4 s hu no)"),
        ("(m z < m u))) ×", "(m z ≤ m u))) ×"),
    ],
    ids=[
        "step",
        "invariant",
        "constant-rank",
        "zero-active",
        "weak-pre",
        "call-sound",
        "loop-sound",
        "weak-decrease",
    ],
)
def test_kernel_rejects_call_and_loop_mutants(transfer, before, after):
    proof, count = transfer
    prefix, checker = proof.split("-- Pure scalar IR")
    assert before in checker
    mutant = prefix + "-- Pure scalar IR" + checker.replace(before, after, 1)
    report = prove(mutant, count)
    assert report["status"] == "unknown" and "failed_goal" in report, report


def test_weakened_callee_post_fails_at_continuation(transfer):
    # Give valid evidence of a tautological post. Only the universally
    # quantified continuation can now fail, even though transfer still runs.
    import re

    proof, count = transfer
    mutant = proof.replace("(w1 ≡ (x0 + w0))", "(w1 ≡ w1)")
    mutant, changes = re.subn(r"λ req\. \(goal\d+ x0 w0 req\)", "λ req. refl", mutant)
    assert changes == 1 and "(w1 ≡ w1)" in mutant
    report = prove(mutant, count)
    assert report["status"] == "unknown" and report["failed_goal"] == count - 1, report
    assert "omega" in report["reason"], report
