"""Exercise the public CLI against real artifacts, the installed tools and documentation."""

import ast
import hashlib
import json
import platform
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from urllib.parse import unquote, urlsplit

import pytest

from pyrattle_verify.cli import main
from pyrattle_verify.standalone import bundle
from scripts.sync_skills import ROOT, mirrors


def run_json(capsys, *args, code=0):
    result = main([*map(str, args), "--json"])
    report = json.loads(capsys.readouterr().out)
    assert report["schema_version"] == 1
    assert result == code, report
    return report


def test_doctor(capsys, tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    (tmp_path / "pyproject.toml").write_text("[tool.pyrattle]\ncache = true\n")
    info = run_json(capsys, "doctor", "--strict")
    assert info["ready_for_verify"] is True
    assert info["python"] == platform.python_version()
    assert info["architecture"] == platform.machine()
    assert info["platform"] == platform.system()
    assert info["antt"]["available"]
    assert (Path(info["antt"]["lib"]) / "native").is_dir()
    assert info["ty"] and info["ruff"]
    assert {"pydantic", "z3"} <= info.keys()
    assert info["cache"] == {
        "path": str(tmp_path.resolve() / ".pyrattle_cache"),
        "exists": False,
        "enabled": True,
    }
    assert not (tmp_path / ".pyrattle_cache").exists()
    monkeypatch.setenv("PYRATTLE_ANTT_HOME", str(tmp_path))
    missing = run_json(capsys, "doctor", "--strict", code=2)
    assert not missing["ready_for_verify"] and missing["antt"]["reason"]
    assert main(["doctor"]) == 0
    assert "AnTT unavailable" in capsys.readouterr().out


def test_replay_emission_and_corruption(tmp_path, capsys):
    path = tmp_path / "module.antt"
    checked = run_json(capsys, "check", ROOT / "examples/maximum.py", "--emit", path)
    data = path.read_bytes()
    good = run_json(capsys, "replay", path)
    assert good["declarations"] == checked["declarations"] > 0
    assert good["status"] == "proven" and good["checker"] == checked["checker"]
    assert good["holes"] == good["axioms"] == 0
    assert good["kernel_checked"] and not good["cached"]
    assert good["sha256"] == hashlib.sha256(data).hexdigest()
    path.write_bytes(data.replace(b"= omega linear", b"= ?", 1))
    bad = run_json(capsys, "replay", path, code=2)
    assert bad["sha256"] != good["sha256"]
    assert bad["holes"] > 0 and not bad["kernel_checked"]


def test_replay_standalone(tmp_path, capsys):
    source, count = bundle(
        {
            name: ((ROOT / f"examples/{name}.py").read_text(), [name])
            for name in ("maximum", "distance")
        }
    )
    path = tmp_path / "wp-all.antt"
    path.write_text(source)
    assert run_json(capsys, "replay", path)["declarations"] == count


@pytest.mark.parametrize("content", [None, b"", b"\xff", b"from std.Path use refl\n"])
def test_replay_requires_proof(tmp_path, capsys, content):
    path = tmp_path / "artifact.antt"
    if content is not None:
        path.write_bytes(content)
    report = run_json(capsys, "replay", path, code=2)
    assert report["status"] == "unknown" and report["reason"]
    assert not report["kernel_checked"]


def test_demo(tmp_path, capsys):
    project = tmp_path / "my checkout"
    assert main(["demo", "--out", str(project)]) == 0
    commands = capsys.readouterr().out
    assert "pyrattle check" in commands and "pyrattle audit" in commands
    assert {p.name for p in project.iterdir()} == {
        "pyproject.toml",
        "checkout.py",
        "test_checkout.py",
    }
    verified = run_json(capsys, "check", project)
    assert verified["wp_checked"] == ["checkout.py:settle"]
    subprocess.run([sys.executable, "test_checkout.py"], cwd=project, check=True)
    source = project / "checkout.py"
    source.write_text(source.read_text().replace("    db.commit()\n", ""))
    bad = run_json(capsys, "check", source, "--wp-only", "--z3", "off", code=2)
    assert bad["kind"] == "wp_obligation" and bad["function"] == "settle"


def test_demo_protects_user_files(tmp_path):
    args = ["demo", "--out", str(tmp_path)]
    original = tmp_path / "test_checkout.py"
    original.write_text("custom")
    with pytest.raises(SystemExit):
        main(args)
    assert not (tmp_path / "checkout.py").exists() and original.read_text() == "custom"
    other = tmp_path / "notes"
    other.write_text("keep")
    assert main([*args, "--force"]) == 0
    assert other.read_text() == "keep" and original.read_text() != "custom"
    original.unlink()
    original.symlink_to(other)
    with pytest.raises(SystemExit):
        main([*args, "--force"])
    assert other.read_text() == "keep"


def test_skill_mirrors():
    expected = dict(mirrors())
    assert set(expected) == set((ROOT / ".agents/skills").rglob("*.md"))
    for path, content in expected.items():
        assert path.read_text() == content, path
    for name in ("pyrattle", "antt"):
        content = expected[ROOT / f".agents/skills/{name}/SKILL.md"]
        assert "pyrattle doctor" in content and "pyrattle replay" in content
    assert "pyrattle demo" in expected[ROOT / ".agents/skills/pyrattle/SKILL.md"]


def test_example_inventory():
    config = tomllib.loads((ROOT / "pyproject.toml").read_text())
    readme = (ROOT / "examples/README.md").read_text()
    rows = re.findall(r"^\| \[.*?\]\((\w+\.py)\) \| (.*?) \|", readme, re.MULTILINE)
    assert len(rows) == 49
    assert {f"examples/{name}" for name, _ in rows} == set(
        config["tool"]["pyrattle"]["include"]
    )
    total = 0
    for name, listed in rows:
        tree = ast.parse((ROOT / "examples" / name).read_text())
        functions = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
        assert re.findall(r"`(\w+)`", listed) == functions, name
        total += len(functions)
    assert total == 139


@pytest.mark.parametrize("doc", ["README.md", "examples/README.md"])
def test_local_links(doc):
    path = ROOT / doc
    links = re.findall(r'\]\(([^)]+)\)|(?:href|src)="([^"]+)"', path.read_text())
    assert links
    for markdown, html in links:
        link = urlsplit(markdown or html)
        if link.scheme or link.netloc:
            continue
        target = path.parent / unquote(link.path) if link.path else path
        assert target.exists(), target
        if link.fragment and target.suffix == ".md":
            headings = re.findall(r"^#+ (.*)$", target.read_text(), re.MULTILINE)
            assert unquote(link.fragment) in {
                re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings
            }, link
