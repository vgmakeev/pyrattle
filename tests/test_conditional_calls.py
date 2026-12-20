"""Replay mutable call effects on the callee's actual comparison arms."""

from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

SOURCE = (
    Path(__file__).resolve().parents[1] / "examples/conditional_calls.py"
).read_text()
LIST = SOURCE.partition("@ensures(lambda audit")[0]


def test_conditional_updates_and_corrupt_frame_selector(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["offer", "choose", "record_offer", "log_offer"]
    assert report["effects"]["choose"]["items"]["may_change_indices"] == [0]
    assert report["effects"]["log_offer"]["audit"]["may_write_keys"] == ["offer"]
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    caller = proof.index("-- IR state for choose")
    corrupt = proof[:caller] + proof[caller:].replace(
        "(of_nat 0) x0 (omega linear)", "(of_nat 1) x0 (omega linear)", 1
    )
    assert proof != corrupt
    assert prove(corrupt, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("amount > 0", "amount != 0"),
        ("    return items[0]", "    else:\n        items[0] = 0\n    return items[0]"),
        ("    if amount > 0:", "    copy = amount\n    if copy > 0:"),
        ("    return selected", "    offer(alias, amount)\n    return items[0]"),
    ],
)
def test_call_instantiation_on_each_arm(before, after):
    report, _ = check_source(
        LIST.replace(before, after), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["offer", "choose"]


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("items[0] = amount", "items[0] = amount + 1"),
        ("return selected", "return selected + 1"),
        ('audit["offer"] = amount', 'audit["account"] = amount'),
        ("return selected", "alias[1] = selected\n    return selected"),
    ],
)
def test_wrong_conditional_effect_blocks_proof(before, after):
    report, _ = check_source(
        SOURCE.replace(before, after), require_ir=True, z3_mode="off"
    )
    assert report["status"] in {"disproven", "unknown"}, report


def test_nested_callee_branch_is_certified():
    source = LIST.replace(
        "        items[0] = amount",
        "        if amount > -1:\n            items[0] = amount",
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["offer", "choose"]


def test_caller_can_use_matching_integer_guard():
    source = LIST.replace(
        "@ensures(lambda items, old_items:",
        """@requires(lambda amount: amount > 0)
@ensures(lambda result, amount: result == amount)
@ensures(lambda items, old_items:""",
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["offer", "choose"]


CASCADE = (Path(__file__).resolve().parents[1] / "examples/cascade.py").read_text()


def test_proxy_chain_replays_every_exit(tmp_path):
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(CASCADE, artifact, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["offer", "forward", "choose"]
    assert report["effects"]["choose"]["items"]["may_change_indices"] == [0]
    proof = artifact.read_text()
    pos = proof.index("-- IR state for choose")
    corrupt = proof[:pos] + proof[pos:].replace(
        "(of_nat 0) (of_nat 100) (omega linear)",
        "(of_nat 1) (of_nat 100) (omega linear)",
        1,
    )
    assert corrupt != proof
    assert prove(corrupt, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("items[0] = 100", "items[0] = 101"),
        ("return offer(items, amount)", "n = offer(items, amount)\n    return n + 1"),
        ("return selected", "items[1] = selected\n    return selected"),
    ],
)
def test_corruption_at_each_level_blocks_success(before, after):
    report, _ = check_source(
        CASCADE.replace(before, after), require_ir=True, z3_mode="off"
    )
    assert report["status"] in {"disproven", "unknown"}, report


def test_conditional_dict_across_multiple_callers():
    source = (
        SOURCE
        + """
@requires(lambda audit: "account" in audit)
@ensures(lambda audit, old_audit: audit["account"] == old_audit["account"])
@ensures(lambda amount, result: result == amount)
def account(audit: dict[str, int], amount: int) -> int:
    alias = audit
    if amount != 0:
        return log_offer(alias, amount)
    return 0
"""
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["effects"]["account"]["audit"]["may_write_keys"] == ["offer"]
