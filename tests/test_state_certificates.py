"""State proofs must establish ordered mutations for every encoded input shape."""

import ast
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

EX = Path(__file__).resolve().parents[1] / "examples"
STATE = (EX / "state.py").read_text()
EFFECTS = (EX / "effects.py").read_text()


@pytest.mark.parametrize(
    ("source", "count", "before", "after"),
    [
        (STATE, 5, " = goal0 x0 x1 x2 ", " = goal1 x0 x1 x2 "),
        (EFFECTS, 4, "((x1 + x0) + x0)", "((x1 + x0) - x0)"),
    ],
)
def test_state_certificates_and_corrupt_evidence(
    tmp_path, source, count, before, after
):
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(source, artifact, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert len(report["ir_checked"]) == count
    assert report["ir_unchecked"] == []
    text = artifact.read_text()
    assert prove(text, report["declarations"])["status"] == "proven"
    bad = text.replace(before, after, 1)
    assert bad != text
    assert prove(bad, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    ("source", "before", "after"),
    [
        (STATE, "target + amount", "target - amount"),
        (STATE, 'counts["paid"] = current + 1', 'counts["paid"] = current + 2'),
        (STATE, "return 0", "return 1"),
        (STATE, "items.append(value)", "items.append(value + 1)"),
        (EFFECTS, "    record(log, amount)\n", ""),
        (
            EFFECTS,
            "return book(accounts, log, amount)",
            "return book(accounts, log, 0)",
        ),
    ],
)
def test_faulty_state_transition_blocks_success(source, before, after):
    mutant = source.replace(before, after)
    assert mutant != source
    report, _ = check_source(mutant, z3_mode="off", require_ir=True)
    assert report["status"] != "proven", report


def test_missing_state_obligation_rejected():
    funcs = translate(ast.parse(STATE))
    funcs[-1].goals.pop()
    with pytest.raises(ValueError, match="missing state IR obligation"):
        verify(funcs, z3_mode="off", require_ir=True)


def test_valid_path_proof_does_not_certify_another_transition():
    funcs = translate(ast.parse(STATE))
    changed = translate(ast.parse(STATE.replace("target + amount", "target - amount")))
    changed[0].goals = funcs[0].goals
    result = verify(changed, z3_mode="off", require_ir=True)
    assert result["status"] == "unknown" and result["stage"] == "ir", result


UPDATE = """from pyrattle_verify import ensures, requires
@requires(lambda items: len(items) == 1)
@ensures(lambda items, result: result == items[0])
@ensures(lambda result: result >= 0)
def update(items: list[int], amount: int) -> int:
    alias = items
    if amount > 0:
        alias[0] = amount
    elif amount != -1:
        items[0] = 0
    else:
        items[0] = 1
    return alias[0]
"""


@pytest.mark.parametrize(
    "test",
    [
        "amount > 0",
        "amount >= 0",
        "0 < amount",
        "0 <= amount",
        "amount == 1",
        "not (amount <= 0 or amount == 1) and amount < 4",
        "amount > 0 and (amount < 2 or amount >= 5)",
        "0 < amount <= 10",
    ],
)
def test_stateful_branch_short_circuit_paths(test):
    source = UPDATE.replace("amount > 0", test)
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["update"]


@pytest.mark.parametrize(
    "before,after",
    [
        ("amount > 0", "amount < 0"),
        ("items[0] = 0", "items[0] = -1"),
        ("return alias[0]", "value = alias[0]\n    return value + 1"),
    ],
)
def test_incorrect_branch_or_write_has_witness(before, after):
    report, _ = check_source(
        UPDATE.replace(before, after), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "disproven", report


def test_state_branch_proof_requires_original_comparison(tmp_path):
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(UPDATE, artifact, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    proof = artifact.read_text()
    bad = proof.replace("(ltb (of_nat 0) x0)", "(ltb x0 (of_nat 0))")
    assert proof != bad
    assert prove(bad, report["declarations"])["status"] == "unknown"


def test_optional_short_circuit_state_branch():
    source = """from pyrattle_verify import ensures, requires
@requires(lambda items: len(items) == 1)
@ensures(lambda result: result >= 0)
def update(items: list[int], amount: int | None) -> int:
    if amount is not None and amount > 0:
        items[0] = amount
    else:
        items[0] = 0
    return items[0]
"""
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report


def test_state_guarded_ensures_and_faulty_mutation():
    guarded = UPDATE.replace(
        "def update(",
        """@ensures(lambda amount, items: not (amount > 0) or items[0] == amount)
@ensures(lambda amount, result: not (-10 <= amount <= -2) or result == 0)
def update(""",
    )
    report, _ = check_source(guarded, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    bad = guarded.replace("alias[0] = amount", "alias[0] = amount + 1")
    failed, _ = check_source(bad, require_ir=True, z3_mode="off")
    assert failed["status"] == "disproven" and failed["inputs"]["amount"] > 0, failed


def test_state_guarded_dictionary_key_presence():
    source = """from pyrattle_verify import ensures
@ensures(lambda amount, audit: not (amount > 0) or audit["credit"] == amount)
def book(audit: dict[str,int], amount: int) -> int:
    if amount > 0:
        audit["credit"] = amount
    return amount
"""
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    bad = source.replace('audit["credit"] = amount', 'audit["other"] = amount')
    failed, _ = check_source(bad, require_ir=True, z3_mode="off")
    assert failed["status"] == "disproven", failed
