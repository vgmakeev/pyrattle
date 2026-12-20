"""AnTT verifies an inductive step for each path through a loop body."""

import ast
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

SOURCE = (Path(__file__).resolve().parents[1] / "examples/branch_loop.py").read_text()


def test_branch_loop_artifact(tmp_path):
    file = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, file, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["process_pairs"]
    proof = file.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for old, new in [
        ("(leb (of_nat 2) v1)", "(ltb (of_nat 2) v1)"),
        ("(v0 + (of_nat 1))", "(v0 + (of_nat 2))"),
        ("goal3 x0 v0 v1 p0 h0 h1", "goal6 x0 v0 v1 p0 h0 h1"),
        ("goal8 x0 v0 v1 p0 h0 h1", "goal5 x0 v0 v1 p0 h0 h1"),
    ]:
        changed = proof.replace(old, new, 1)
        assert changed != proof
        assert prove(changed, report["declarations"])["status"] == "unknown"


def test_missing_back_edge_rejected():
    (fn,) = translate(ast.parse(SOURCE))
    del fn.goals[6:9]
    with pytest.raises(ValueError, match="loop goals"):
        verify([fn], require_ir=True, z3_mode="off")


@pytest.mark.parametrize(
    ("old", "new"),
    [
        ("done += 1", "done += 2"),
        ("left -= 2", "left -= 1"),
        ("left >= 2", "left >= 1"),
    ],
)
def test_changed_body_rejected(old, new):
    report, _ = check_source(SOURCE.replace(old, new), z3_mode="off", require_ir=True)
    assert report["status"] in ("unknown", "disproven"), report


def test_nested_short_circuit_and_continuation():
    source = (
        SOURCE[: SOURCE.index("        if left")]
        + """        if left >= 4 and not left == 5:
            if left > 8:
                done += 2
                left -= 2
            done += 1
            left -= 1
        left -= 1
        done += 1
    return done
"""
    )
    report, _ = check_source(source, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["process_pairs"]
    assert report["obligations"] == 16
