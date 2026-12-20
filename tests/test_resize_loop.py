"""Changing length requires induction and a proof before each removal."""

import ast
import runpy
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
SOURCE = (EXAMPLES / "resize_loop.py").read_text()


def test_length_and_removal_proofs(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, z3_mode="off", require_ir=True)
    assert report["status"] == "proven" and report["ir_checked"] == [
        "extend_by",
        "empty",
        "build",
    ], report
    assert report["while_translation"] == dict.fromkeys(report["ir_checked"], "matched")
    assert report["effects"]["empty"]["items"] == {
        "possible_changes": ["length", "elements"]
    }
    assert report["obligations"] == 28
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for old, new in [
        ("(v0 + (of_nat 1)) (v1 - (of_nat 1)) k)", "v0 (v1 - (of_nat 1)) k)"),
        ("(checked3 : ((of_nat 0) < v0))", "(checked3 : ((of_nat 1) < v0))"),
        ("(v0 - (of_nat 1)) (v1 + (of_nat 1)) k)", "v0 (v1 + (of_nat 1)) k)"),
    ]:
        mutant = proof.replace(old, new, 1)
        assert mutant != proof
        assert prove(mutant, report["declarations"])["status"] == "unknown"
    api = runpy.run_path(str(EXAMPLES / "resize_loop.py"))
    for n in (0, 1, 4, 20):
        items = list(range(n))
        assert api["empty"](items) == n and items == []
        assert api["extend_by"](items, n) == n and len(items) == n
        assert api["build"](n) == n


@pytest.mark.parametrize(
    "old,new",
    [
        ("        items.pop()", "        items.pop()\n        items.pop()"),
        ("        left -= 1", "        left -= 0"),
        (
            "        alias.append(left)",
            "        alias.append(left)\n        alias.append(left)",
        ),
        ("    return removed", "    return removed + 1"),
    ],
)
def test_failed_resize_step_is_not_certified(old, new):
    functions = translate(ast.parse(SOURCE.replace(old, new, 1)))
    report = verify(functions, z3_mode="off", require_ir=True)
    assert report["status"] in {"unknown", "disproven"}, report
    if "pop" in old:
        assert report["obligation"] == "pop nonempty"


def test_missing_nonempty_lemma_blocks_the_induction():
    empty = translate(ast.parse(SOURCE))[1]
    empty.goals[:] = [g for g in empty.goals if g.kind != "pop nonempty"]
    with pytest.raises(ValueError, match="obligations"):
        verify([empty], z3_mode="off", require_ir=True)


@pytest.mark.parametrize(
    "old,new",
    [
        ("alias.append(left)", "alias.append(items[0])"),
        ("alias.append(left)", "alias.append(unknown)"),
        ("items.pop()", "removed = items.pop()"),
        ("return len(items)", "return items[0]"),
        ("len(items) == len(old_items) + count", "items[0] == 0"),
    ],
)
def test_length_abstraction_cannot_hide_element_reads(old, new):
    with pytest.raises(ValueError):
        translate(ast.parse(SOURCE.replace(old, new, 1)))


def test_branch_can_remove_one_or_two_elements():
    source = SOURCE.replace(
        "        items.pop()",
        """        if len(items) >= 2:
            items.pop()
            removed += 1
        items.pop()""",
    )
    fn = translate(ast.parse(source))[1]
    assert len([g for g in fn.goals if g.kind == "pop nonempty"]) == 3
    assert verify([fn], z3_mode="off", require_ir=True)["status"] == "proven"


def test_unbounded_growth_cannot_be_mistaken_for_a_finite_frame():
    with pytest.raises(ValueError, match="unbounded list resizing"):
        translate(
            ast.parse(
                SOURCE
                + """
@ensures(lambda result: result >= 0)
def caller(items:list[int])->int:
    return extend_by(items,1)
"""
            )
        )
