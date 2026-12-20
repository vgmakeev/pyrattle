import json
import runpy
from pathlib import Path

import pytest

from pyrattle_verify.cli import main

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/transfer.py"


def check(tmp_path, capsys, source, code):
    file = tmp_path / "sample.py"
    file.write_text(source)
    assert main(["check", str(file), "--json"]) == code
    return json.loads(capsys.readouterr().out)


def test_loop_and_branching_call(tmp_path, capsys):
    report = check(tmp_path, capsys, EXAMPLE.read_text(), 0)
    assert report["obligations"] == 14
    credit = runpy.run_path(str(EXAMPLE))["credit"]
    for n in [-5, 0, 3, 200]:
        assert credit(-10, n) == -10 + max(0, n)


@pytest.mark.parametrize(
    ("old", "new", "obligation"),
    [
        ("credited + 1", "credited + 2", "invariant preservation"),
        ("decreases(remaining)", "decreases(amount)", "strict decrease"),
        ("decreases(remaining)", "decreases(-remaining)", "measure nonnegative"),
        (
            "credited = credited + 1",
            "if remaining == 0:\n            credited = credited + 2\n        else:\n            credited = credited + 1",
            "invariant preservation",
        ),
        ("return credited", "return credited + 1", "ensures"),
    ],
)
def test_induction_step_must_hold(tmp_path, capsys, old, new, obligation):
    result = check(tmp_path, capsys, EXAMPLE.read_text().replace(old, new), 2)
    assert result["status"] == "unknown"
    assert result["obligation"].startswith(obligation)
    assert result["abstract_state"]


def test_entry_obligation_includes_zero_iterations(tmp_path, capsys):
    source = EXAMPLE.read_text().replace("0 <= remaining", "0 < remaining")
    report = check(tmp_path, capsys, source, 1)
    assert report["obligation"] == "invariant entry"
    assert report["inputs"]["amount"] == 0


def test_abstract_output_is_not_a_runtime_witness(tmp_path, capsys):
    source = """from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def identically_zero(x: int) -> int:
    return 0

@ensures(lambda result: result == 0)
def caller(x: int) -> int:
    return identically_zero(x)
"""
    report = check(tmp_path, capsys, source, 2)
    assert report["status"] == "unknown"
    assert report["abstract_state"][0]["value"] > 0
    stronger = source.replace("result >= 0", "result == 0")
    assert check(tmp_path, capsys, stronger, 0)["status"] == "proven"


def test_call_precondition_before_postcondition(tmp_path, capsys):
    source = """from pyrattle_verify import requires, ensures

@requires(lambda n: n > 0)
@ensures(lambda n, result: 0 < result == n)
def positive(n: int) -> int:
    return n

@ensures(lambda result: result > 0)
def caller(n: int) -> int:
    return positive(n)
"""
    report = check(tmp_path, capsys, source, 1)
    assert report["inputs"]["n"] <= 0
    assert report["obligation"] == "requires positive"


def test_intermediate_assertion_is_proved(tmp_path, capsys):
    source = """from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def identity(x: int) -> int:
    assert x >= 0
    return x
"""
    assert check(tmp_path, capsys, source, 1)["obligation"] == "assertion"


@pytest.mark.parametrize(
    "change",
    [
        "decreases = 1",
        "remaining = amount",
        "while amount > 0:\n            break",
    ],
)
def test_no_implicit_loop_axioms(tmp_path, capsys, change):
    source = EXAMPLE.read_text().replace("decreases(remaining)", change)
    assert check(tmp_path, capsys, source, 2)["status"] == "unsupported"


def test_call_on_sibling_path_does_not_make_witness_abstract(tmp_path, capsys):
    source = """from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def zero(x: int) -> int:
    return 0

@ensures(lambda result: result >= 0)
def caller(x: int) -> int:
    if x >= 0:
        return zero(x)
    return x
"""
    report = check(tmp_path, capsys, source, 1)
    assert report["status"] == "disproven"
    assert report["inputs"]["x"] < 0
