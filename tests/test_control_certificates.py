"""AnTT checks short-circuit paths and finite list index partitions."""

import ast
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, generate, prove, verify
from pyrattle_verify.frontend import translate

SLOTS = (Path(__file__).resolve().parents[1] / "examples/slots.py").read_text()
GUARDED = """from pyrattle_verify import ensures
@ensures(lambda result: result >= 0)
def get(index: int) -> int:
    xs = [3, 7]
    if not (index < -2 or index >= 2):
        item = xs[index]
        return item
    return 0
"""


def run(source, artifact=None):
    return check_source(source, artifact, require_ir=True, z3_mode="off")[0]


def test_dynamic_alias_and_chained_comparison(tmp_path):
    path = tmp_path / "Lib.antt"
    report = run(SLOTS, path)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["update_slot", "last_price"]
    text = path.read_text()
    for old, new in (
        ("goal4 x0 x1 p0 p1", "goal5 x0 x1 p0 p1"),
        ("goal34 x0 (omega linear)", "goal31 x0 (omega linear)"),
    ):
        corrupted = text.replace(old, new, 1)
        assert corrupted != text
        assert prove(corrupted, report["declarations"])["status"] == "unknown"


def test_alias_written_to_wrong_slot():
    report = run(SLOTS.replace("alias[index]", "alias[0]"))
    assert report["status"] == "disproven", report
    assert report["inputs"]["index"] in (-1, 1)


def test_guarded_read_short_circuits():
    report = run(GUARDED)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["get"]


@pytest.mark.parametrize(
    ("condition", "index"),
    [("index < -3 or index >= 2", -3), ("index < -2 or index > 2", 2)],
)
def test_first_invalid_index(condition, index):
    report = run(GUARDED.replace("index < -2 or index >= 2", condition))
    assert report["status"] == "disproven", report
    assert report["inputs"] == {"index": index}


@pytest.mark.parametrize(("index", "expected"), [(-2, 3), (-1, 7), (0, 3), (1, 7)])
def test_signed_position(index, expected):
    source = f"""from pyrattle_verify import ensures, requires
@requires(lambda i: i == {index})
@ensures(lambda result: result == {expected})
def at(i: int) -> int:
    xs = [3, 7]
    return xs[i]
"""
    report = run(source)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["at"]


def test_unguarded_dynamic_write_has_a_witness():
    report = run(SLOTS.replace("@requires(lambda index: -2 <= index < 2)", ""))
    assert report["status"] == "disproven", report
    assert report["inputs"]["index"] not in range(-2, 2)


@pytest.mark.parametrize("position", [0, 1, 2, 3, -1])
def test_omitted_bound_or_branch_rejected(position):
    functions = translate(ast.parse(SLOTS))
    del functions[0].goals[position]
    with pytest.raises(ValueError, match="IR paths"):
        verify(functions, require_ir=True, z3_mode="off")


@pytest.mark.parametrize("position", [0, 1, 2, 3])
def test_true_but_wrong_bound_is_rejected(position):
    functions = translate(ast.parse(SLOTS))
    fn = functions[0]
    # Keep all path lemmas individually true while replacing a write or read
    # bound with the opposite bound. The IR certificate needs both.
    fn.goals[position].claim = fn.goals[position ^ 1].claim
    assert (
        prove(generate([(fn, g) for g in fn.goals]), len(fn.goals))["status"]
        == "proven"
    )
    report = verify(functions, require_ir=True, z3_mode="off")
    assert report["status"] == "unknown" and report["stage"] == "ir", report


def test_equal_lists_are_not_aliases_and_rebinding_breaks_alias():
    source = """from pyrattle_verify import ensures, requires
@requires(lambda i: -2 <= i < 2)
@ensures(lambda result: result == 0)
def update(i: int) -> int:
    original = [0, 0]
    other = [0, 0]
    alias = original
    if i != 0 and not (i == -1):
        alias = other
        alias[i] = 1
    else:
        other[i] = 1
    return original[i]
"""
    assert run(source)["ir_checked"] == ["update"]
    report = run(source.replace("alias = other", "alias = original"))
    assert report["status"] == "disproven", report
    assert report["inputs"]["i"] in (-2, 1)
