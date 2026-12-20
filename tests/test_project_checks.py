import json
from pathlib import Path

import pytest

from pyrattle_verify.cli import main

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def scan(capsys, code, *paths):
    assert main(["check", *paths, "--z3", "off", "--json"]) == code
    return json.loads(capsys.readouterr().out)


def test_discovery_checks_only_marked_modules_and_never_imports(
    tmp_path, monkeypatch, capsys
):
    monkeypatch.chdir(tmp_path)
    rules = tmp_path / "rules"
    rules.mkdir()
    (rules / "quantity.py").write_bytes((EXAMPLES / "quantity.py").read_bytes())
    (tmp_path / "app.py").write_text('raise RuntimeError("do not run")')
    (tmp_path / ".venv").mkdir()
    (tmp_path / ".venv/bad.py").write_text("syntax error")
    (tmp_path / "alias.py").symlink_to(rules / "quantity.py")
    report = scan(capsys, 0)
    assert report["status"] == "proven"
    assert report["unmarked"] == ["app.py"]
    assert report["excluded"] == [".venv", "alias.py"]
    assert [r["path"] for r in report["reports"]] == ["rules/quantity.py"]
    assert report["reports"][0]["z3"] is False


def test_project_blocks_payment_mismatch_and_keeps_all_reports(tmp_path, capsys):
    source = (EXAMPLES / "payment.py").read_text()
    (tmp_path / "a.py").write_text(
        source.replace("\n        and payment.amount == order.total\n", "\n")
    )
    (tmp_path / "b.py").write_text(source)
    report = scan(capsys, 1, str(tmp_path))
    assert report["status"] == "failed"
    bad, good = report["reports"]
    assert good["status"] == "proven"
    assert bad["status"] == "disproven"
    assert bad["inputs"]["payment"]["amount"] != bad["inputs"]["order"]["total"]


@pytest.mark.parametrize(
    "source",
    [
        "x = 1",
        "def invalid(",
        "from pyrattle_verify import verified as v\n@v\ndef f(a: int) -> int: return a",
        "from pyrattle_verify import verified\nclass Nested:\n    @verified\n    def f(self): pass",
    ],
)
def test_incomplete_project_is_never_green(tmp_path, capsys, source):
    (tmp_path / "rules.py").write_text(source)
    report = scan(capsys, 2, str(tmp_path))
    assert report["status"] == "incomplete"
    assert report.get("reason") or report["reports"][0]["status"] == "unsupported"
