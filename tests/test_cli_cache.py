"""Content cache and runtime verification are independent policy decisions."""

import json
import runpy

import pytest

from pyrattle_verify import VerificationError, cli

RULES = """from typing import Annotated
from pydantic import Field
from pyrattle_verify import requires, ensures, verified

@verified
@ensures(lambda result, x: result == x + 1)
def inc(x: Annotated[int, Field(ge=0)]) -> int:
    return x + 1
"""
CLIENT = """from .rules import inc
from pyrattle_verify import requires, ensures, verified

@verified
@requires(lambda x: x >= 0)
@ensures(lambda result, x: result == x + 1)
def next_value(x: int) -> int:
    return inc(x)
"""


def check(capsys, path, *args, mode="off"):
    assert cli.main(["check", str(path), "--json", "--z3", mode, *args]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["status"] == "proven"
    return report


def test_cold_hot_flags_and_fresh_emit(tmp_path, capsys, monkeypatch):
    file = tmp_path / "rules.py"
    file.write_text(RULES)
    assert not check(capsys, file)["cached"]
    assert not (tmp_path / ".pyrattle_cache").exists()
    cold = check(capsys, file, "--cache")
    assert not cold["cached"]

    def forbidden(*args, **kwargs):
        pytest.fail("cache hit invoked verification")

    with monkeypatch.context() as patch:
        patch.setattr(cli, "check_source", forbidden)
        assert check(capsys, file, "--cache") == dict(cold, cached=True)
    assert not check(capsys, file, "--cache", "--wp-only")["cached"]
    assert not check(capsys, file, "--cache", mode="auto")["cached"]
    assert not check(capsys, file, "--no-cache")["cached"]
    artifact = tmp_path / "proof.antt"
    assert not check(capsys, file, "--cache", "--emit", str(artifact))["cached"]
    assert artifact.is_file()
    file.write_text(RULES.replace("ge=0", "ge=1"))
    assert not check(capsys, file, "--cache")["cached"]
    file.write_text(RULES.replace("return x + 1", "return x + 2"))
    for _ in range(2):
        assert cli.main(["check", str(file), "--json", "--cache", "--z3", "off"]) != 0
        assert not json.loads(capsys.readouterr().out)["cached"]


def test_sibling_policy_and_project_hits(tmp_path, capsys):
    rules = tmp_path / "rules.py"
    rules.write_text(RULES)
    file = tmp_path / "client.py"
    file.write_text(CLIENT)
    (tmp_path / "pyproject.toml").write_text(
        '[tool.pyrattle]\ncache=true\ninclude=["client.py"]\n'
    )
    assert not check(capsys, file, "--wp-only")["cached"]
    hit = check(capsys, tmp_path, "--wp-only")
    assert hit["cached"] and hit["reports"][0]["cached"]
    rules.write_text(RULES.replace("ge=0", "ge=-1"))
    assert not check(capsys, file, "--wp-only")["cached"]
    assert check(capsys, file, "--wp-only")["cached"]
    assert not check(capsys, tmp_path, "--no-cache", "--wp-only")["cached"]
    for entry in (tmp_path / ".pyrattle_cache").glob("*.json"):
        entry.write_text("{")
    assert not check(capsys, file, "--wp-only")["cached"]


def test_verify_on_import_env_overrides_policy(tmp_path, monkeypatch):
    config = tmp_path / "pyproject.toml"
    config.write_text("[tool.pyrattle]\nverify_on_import=false\n")
    folder = tmp_path / "nested"
    folder.mkdir()
    file = folder / "rules.py"
    file.write_text(RULES.replace("return x + 1", "return x + 2"))
    monkeypatch.delenv("PYRATTLE_VERIFY_ON_IMPORT", raising=False)
    assert "inc" in runpy.run_path(str(file))
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", "1")
    with pytest.raises(VerificationError):
        runpy.run_path(str(file))
    config.write_text("[tool.pyrattle]\nverify_on_import=true\n")
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", "0")
    assert "inc" in runpy.run_path(str(file))
