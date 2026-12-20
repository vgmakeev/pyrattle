"""Index partitions must remove the selected item and update every alias."""

import ast
import runpy
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, verify
from pyrattle_verify.frontend import translate

PATH = Path(__file__).resolve().parents[1] / "examples/pop_index.py"
SOURCE = PATH.read_text()


def strict(source):
    return check_source(source, require_ir=True, z3_mode="off")[0]


def test_pop_index_certificates_match_python():
    report = strict(SOURCE)
    assert report["ir_checked"] == ["take_and_sum", "remove_at"]
    assert report["effects"]["remove_at"]["items"]["possible_removal_counts"] == [1]
    api = runpy.run_path(str(PATH))
    for index in range(-2, 2):
        assert api["take_and_sum"](7, 13, index) == 20
    for index in range(-3, 3):
        data = [11, 17, 23]
        expected = data.copy()
        assert api["remove_at"](data, index + 1) == expected.pop(index)
        assert data == expected


@pytest.mark.parametrize(
    ("old", "new", "arg", "bad"),
    [
        ("-2 <= index", "-3 <= index", "index", -3),
        ("index < 2", "index <= 2", "index", 2),
        ("position <= 3", "position <= 4", "position", 4),
        ("-2 <= position", "-3 <= position", "position", -3),
    ],
)
def test_first_invalid_index_replays(tmp_path, old, new, arg, bad):
    source = SOURCE.replace(old, new)
    report = strict(source)
    assert report["status"] == "disproven" and report["inputs"][arg] == bad
    path = tmp_path / "bad.py"
    path.write_text(source)
    with pytest.raises(IndexError):
        runpy.run_path(str(path))[report["function"]](**report["inputs"])


@pytest.mark.parametrize("which", [0, 1])
def test_wrong_bound_cannot_justify_a_dynamic_pop(which):
    funcs = translate(ast.parse(SOURCE))
    goals = funcs[which].goals
    goals[0].claim = goals[1].claim
    report = verify(funcs, z3_mode="off", require_ir=True)
    assert report["status"] == "unknown" and report["stage"] == "ir", report


@pytest.mark.parametrize("which", [0, 1])
def test_incomplete_signed_partition_rejected(which):
    funcs = translate(ast.parse(SOURCE))
    funcs[which].goals.pop()
    with pytest.raises(ValueError, match="IR paths|missing state"):
        verify(funcs, z3_mode="off", require_ir=True)


def test_rebound_index_and_alias_observe_the_right_value():
    source = """from pyrattle_verify import ensures,requires
@requires(lambda i: -2<=i<2)
@ensures(lambda result:result==35)
def total(i:int)->int:
    xs=[12,23]
    alias=xs
    i=alias.pop(i)
    y=xs[0]
    return y+i
"""
    assert strict(source)["status"] == "proven"
    report = strict(source.replace("alias=xs", "alias=[12,23]"))
    assert report["status"] == "disproven"


def test_unguarded_unknown_length_stays_unsupported():
    with pytest.raises(ValueError, match="fixed list length"):
        translate(
            ast.parse(SOURCE.replace("@requires(lambda items: len(items) == 3)", ""))
        )


def test_empty_local_dynamic_pop_cannot_pass():
    source = """from pyrattle_verify import ensures
@ensures(lambda result:result==1)
def take(i:int)->int:
    items=[1]
    items.pop()
    return items.pop(i)
"""
    assert strict(source)["status"] == "disproven"
