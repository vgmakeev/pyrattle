import json
import runpy
import subprocess
from pathlib import Path

import pytest

from pyrattle_verify import ContractError, VerificationError
from pyrattle_verify.backend import prove
from pyrattle_verify.cli import main

ROOT = Path(__file__).resolve().parents[1]
IMPORT = "from pyrattle_verify import ensures, requires, verified\n"


def run(path, capsys, status=0):
    assert main(["check", str(path), "--json"]) == status
    return json.loads(capsys.readouterr().out)


def test_no_antt_process_when_verifying_at_import(monkeypatch):
    commands = []
    real_run = subprocess.run

    def track(argv, **kwargs):
        commands.append(Path(argv[0]).name)
        return real_run(argv, **kwargs)

    monkeypatch.setattr(subprocess, "run", track)
    api = runpy.run_path(str(ROOT / "examples/balance.py"))
    assert commands == ["ty", "ruff"]
    for n in range(10):
        assert api["try_payment"](balance=n, amount=1) == max(0, n - 1)
    with pytest.raises(ContractError):
        api["withdraw"](4, 5)
    with pytest.raises(TypeError):
        api["withdraw"](True, 1)
    assert commands == ["ty", "ruff"]


def test_bad_function_blocks_import(tmp_path):
    path = tmp_path / "invalid.py"
    path.write_text(
        IMPORT
        + """@verified
@ensures(lambda result: result >= 0)
def f(x: int) -> int:
    return x
"""
    )
    with pytest.raises(VerificationError, match="disproven"):
        runpy.run_path(str(path))


def test_signed_arithmetic(capsys):
    assert run(ROOT / "examples/distance.py", capsys)["obligations"] == 6


def test_witness_replays(capsys):
    path = ROOT / "examples/broken.py"
    report = run(path, capsys, 1)
    assert report["status"] == "disproven"
    with pytest.raises(ContractError, match="postcondition"):
        runpy.run_path(str(path))["refund"](**report["inputs"])


def test_bad_caller(tmp_path, capsys):
    path = tmp_path / "caller.py"
    path.write_text(
        IMPORT
        + """@requires(lambda x: x > 0)
@ensures(lambda result: result >= 0)
def f(x: int) -> int:
    return x

@ensures(lambda result, n: result == n)
def g(n: int) -> int:
    return f(n)
"""
    )
    report = run(path, capsys, 1)
    assert report["obligation"] == "requires f"
    assert report["inputs"]["n"] <= 0


@pytest.mark.parametrize(
    "body",
    [
        "return x // -2",
        "return x % -2",
        "return True",
        "return x * x",
        "return f(x)",
        "return x\n    yield x",
        "if x < 0:\n        return x",
    ],
)
def test_reject_unsupported(body, tmp_path, capsys):
    path = tmp_path / "bad.py"
    path.write_text(
        IMPORT
        + "@ensures(lambda result: result >= 0)\ndef f(x: int) -> int:\n    "
        + body
        + "\n"
    )
    assert run(path, capsys, 2)["status"] == "unsupported"


def test_contradictory_preconditions(tmp_path, capsys):
    path = tmp_path / "empty.py"
    path.write_text(
        IMPORT
        + """@requires(lambda x: 0 < x < 0)
@ensures(lambda result: result >= 0)
def f(x: int) -> int:
    return x
"""
    )
    assert run(path, capsys, 1)["status"] == "inconsistent"


def test_never_execute_input(tmp_path, capsys):
    path = tmp_path / "effect.py"
    flag = tmp_path / "ran"
    path.write_text(IMPORT + f"open({str(flag)!r}, 'w')\n")
    assert run(path, capsys, 2)["status"] == "unsupported"
    assert not flag.exists()


def test_missing_checker(monkeypatch, tmp_path, capsys):
    monkeypatch.setenv("PYRATTLE_ANTT_HOME", str(tmp_path))
    assert run(ROOT / "examples/balance.py", capsys, 2)["status"] == "unknown"


@pytest.mark.parametrize("body", ["?", "omega linear"])
def test_antt_refuses_holes_and_incorrect_claims(body):
    text = f"""from native.Int use linear, ℤ, ◌<◌
goal0 : (x : ℤ) → x < x
goal0 x = {body}
"""
    assert prove(text, 1)["status"] == "unknown"


def test_emitted_proof_checked_again(tmp_path):
    output = tmp_path / "Lib.antt"
    assert (
        main(
            [
                "check",
                str(ROOT / "examples/balance.py"),
                "--paths-only",
                "--emit",
                str(output),
            ]
        )
        == 0
    )
    proof = output.read_text()
    assert prove(proof, 10)["status"] == "proven"
    assert prove(proof, 11)["status"] == "unknown"
