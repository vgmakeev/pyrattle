"""Signed indices in loop steps must select the right register and prove safety."""

import ast
import runpy
from dataclasses import replace
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

PATH = Path(__file__).resolve().parents[1] / "examples/index_loop.py"
SOURCE = PATH.read_text()


def test_signed_alias_and_computed_read(tmp_path):
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, artifact, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["credit_slot", "sum_nonnegative"]
    assert report["obligations"] == 90
    assert report["while_translation"] == {
        "credit_slot": "matched",
        "sum_nonnegative": "matched",
    }
    assert report["effects"]["credit_slot"]["items"]["may_change_indices"] == [0, 1]
    assert report["effects"]["sum_nonnegative"]["items"]["may_change_indices"] == []
    functions = runpy.run_path(str(PATH))
    for slot in range(-2, 2):
        for count in (0, 1, 4):
            data = [7, 2]
            assert functions["credit_slot"](data, slot, count) == 9 + count
            assert data == ([7 + count, 2] if slot % 2 == 0 else [7, 2 + count])
            assert functions["sum_nonnegative"](data) == 9 + count
    proof = artifact.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for before, after in [
        ("(ltb x0 (of_nat 0))", "(ltb x0 (of_nat 1))"),
        (
            "checked5 : ((v1 - (of_nat 1)) < (of_nat 2))",
            "checked5 : ((v1 - (of_nat 1)) < (of_nat 1))",
        ),
    ]:
        broken = proof.replace(before, after, 1)
        assert broken != proof
        assert prove(broken, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    ("before", "after", "index"),
    [
        ("-2 <= slot", "-3 <= slot", 0),
        ("slot < 2", "slot <= 2", 0),
        ("items[slot] =", "items[slot + 1] =", 0),
        ("items[left - 1]", "items[left]", 1),
        ("current + 1", "current + 2", 0),
    ],
)
def test_missing_bounds_or_wrong_updates_do_not_prove(before, after, index):
    fn = translate(ast.parse(SOURCE.replace(before, after)))[index]
    assert verify([fn], z3_mode="off", require_ir=True)["status"] in (
        "unknown",
        "disproven",
    )


def test_deleting_or_weakening_a_dynamic_bound_is_detected():
    fn = translate(ast.parse(SOURCE))[0]
    indices = [
        i for i, g in enumerate(fn.goals) if g.kind.startswith("index ") and g.symbols
    ]
    assert len(indices) == 10
    for i in indices:
        goal = fn.goals.pop(i)
        with pytest.raises(ValueError, match="bounds"):
            verify([fn], z3_mode="off", require_ir=True)
        fn.goals.insert(i, replace(goal, claim=fn.goals[0].claim))
        with pytest.raises(ValueError, match="obligations"):
            verify([fn], z3_mode="off", require_ir=True)
        fn.goals[i] = goal


@pytest.mark.parametrize("op", ["+=", "-="])
def test_augmented_update_checks_the_selected_cell_once(op):
    source = SOURCE.split("@requires(lambda items: len(items) == 2 and items[0]")[0]
    source = source.replace("    current = 0\n", "").replace(
        "        current = alias[slot]\n        items[slot] = current + 1",
        f"        alias[slot] {op} 1",
    )
    (fn,) = translate(ast.parse(source))
    report = verify([fn], z3_mode="off", require_ir=True)
    assert report["status"] == ("proven" if op == "+=" else "unknown"), report
    assert len([g for g in fn.goals if g.kind.startswith("index ") and g.symbols]) == 2
