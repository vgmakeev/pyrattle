"""Exercise the public CLI with both solver policies and strict typing."""

import json
from importlib.util import find_spec
from pathlib import Path

import pytest

from pyrattle_verify.cli import main

ROOT = Path(__file__).resolve().parents[1]
Z3_INSTALLED = find_spec("z3") is not None


def run_file(path, capsys, expected, mode="auto"):
    assert main(["check", str(path), "--json", "--z3", mode]) == expected
    return json.loads(capsys.readouterr().out)


def test_auto_and_explicit_opt_out(capsys):
    source = ROOT / "examples/balance.py"
    auto = run_file(source, capsys, 0)
    off = run_file(source, capsys, 0, "off")
    assert auto["ty"] == off["ty"] == "passed"
    assert auto["z3"] is Z3_INSTALLED
    assert off["z3"] is False
    assert auto["obligations"] == off["obligations"] == 10


def test_explicit_z3(capsys):
    result = run_file(
        ROOT / "examples/broken.py", capsys, 1 if Z3_INSTALLED else 2, "on"
    )
    if Z3_INSTALLED:
        assert result["status"] == "disproven" and result["z3"] is True
    else:
        assert result["status"] == "unknown"
        assert "pyrattle-verify[z3]" in result["reason"]


def test_missing_small_witness_is_inconclusive(tmp_path, capsys):
    path = tmp_path / "sparse.py"
    path.write_text("""from pyrattle_verify import ensures, requires

@requires(lambda x: 2 * x == 100)
@ensures(lambda result: result == 50)
def half(x: int) -> int:
    return x
""")
    # The small candidate set doesn't include 50. No vacuous proof is accepted.
    assert run_file(path, capsys, 2, "off")["status"] == "unknown"
    if Z3_INSTALLED:
        assert run_file(path, capsys, 0, "on")["status"] == "proven"


@pytest.mark.parametrize(
    ("contract", "body", "expected"),
    [
        ('result >= "zero"', "x", "unsupported-operator"),
        ("result + x", "x", "invalid-explicit-return"),
        ("result >= x", '"value"  # type: ignore', "invalid-explicit-return"),
    ],
)
def test_ty_catches_predicate_and_body_errors(
    tmp_path, capsys, contract, body, expected
):
    path = tmp_path / "types.py"
    path.write_text(f"""from pyrattle_verify import ensures
@ensures(lambda x, result: {contract})
def f(x: int) -> int:
    return {body}
""")
    report = run_file(path, capsys, 2)
    assert report["stage"] == "ty"
    assert any(
        d["rule"] == expected
        and d["line"] == (2 if body == "x" else 4)
        and d["contract"] == (body == "x")
        for d in report["diagnostics"]
    ), report


def test_ty_cannot_be_suppressed(tmp_path, capsys):
    path = tmp_path / "hidden.py"
    path.write_text("""from pyrattle_verify import ensures
@ensures(lambda x, result: result == x)
def identity(x: int) -> int:
    return x  # ty: ignore
""")
    assert run_file(path, capsys, 2)["stage"] == "ty"
