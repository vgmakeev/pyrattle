"""List loops carry cell identity and post-state through each induction step."""

import ast
import runpy
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

PATH = Path(__file__).resolve().parents[1] / "examples/cell_loop.py"
SOURCE = PATH.read_text()


def test_fixed_cells_and_aliases_match_python_and_replay(tmp_path):
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, artifact, z3_mode="off", require_ir=True)
    assert report["status"] == "proven" and report["obligations"] == 48, report
    assert report["while_translation"] == {
        "credit_each": "matched",
        "shift": "matched",
        "drain": "matched",
    }
    assert report["effects"]["shift"]["stock"]["may_change_indices"] == [0, 1]
    assert report["effects"]["credit_each"]["amounts"]["may_change_indices"] == [0]
    functions = runpy.run_path(str(PATH))
    for n in (0, 1, 2, 5, 30):
        data = [3, -4]
        assert functions["credit_each"](data, n) == 3 + n
        assert data == [3 + n, -4]
        assert functions["shift"](data, n) == n
        assert data == [3, n - 4]
        counts = [n]
        assert functions["drain"](counts) == 0 and counts == [0]
    proof = artifact.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for before, after in [
        ("(v1 + (of_nat 1)) k)", "v1 k)"),
        ("(v2 + (of_nat 1)) k)", "(v2 + (of_nat 2)) k)"),
        ("(leb (of_nat 2) v0)", "(ltb (of_nat 2) v0)"),
    ]:
        altered = proof.replace(before, after, 1)
        assert altered != proof
        assert prove(altered, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    "before,after",
    [
        ("alias[-2]", "alias[-1]"),
        ("amounts[0] + 1", "amounts[0] + 2"),
        ("stock[1] + 1", "stock[1] + 2"),
        ("items[0] -= 2", "items[0] -= 0"),
    ],
)
def test_bad_transition_cannot_prove_contract(before, after):
    assert SOURCE.count(before) == 1
    fns = translate(ast.parse(SOURCE.replace(before, after)))
    assert verify(fns, z3_mode="off", require_ir=True)["status"] in (
        "unknown",
        "disproven",
    )


def test_bounds_and_induction_are_both_mandatory():
    for index in (0, 2, 5, 8, 14):
        fn = translate(ast.parse(SOURCE))[0]
        fn.goals.pop(index)
        with pytest.raises(ValueError, match="obligations|bounds"):
            verify([fn], z3_mode="off", require_ir=True)


def test_local_alias_with_a_conditional_write_and_shared_tail():
    source = """from pyrattle_verify import decreases, ensures, invariant, requires
@requires(lambda n:n>=0)
@ensures(lambda result,n:result==n)
def count(n:int)->int:
    items=[0]
    other=items
    left=n
    while left>0:
        invariant(left>=0 and left+items[0]==n)
        decreases(left)
        if left>=2:
            other[0]+=1
            left-=1
        items[-1]+=1
        left-=1
    return other[0]
"""
    report = verify(translate(ast.parse(source)), z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report


@pytest.mark.parametrize("key", ["-3", "2"])
def test_out_of_range_literal_writes_are_rejected(key):
    with pytest.raises(ValueError, match="in-range literal"):
        translate(ast.parse(SOURCE.replace("alias[-2]", f"alias[{key}]")))
