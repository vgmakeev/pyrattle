"""Python boundary guards and machine-readable, path-independent project checks."""

import json
import runpy
from pathlib import Path

import pytest

from pyrattle_verify import ContractError, backend, symbolic
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.cli import main

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/safety_shield.py"
SOURCE = EXAMPLE.read_text()


def test_project_direct_wp_avoids_path_generation(monkeypatch, capsys):
    def forbidden(*args, **kwargs):
        pytest.fail("WP-only entered the path engine")

    monkeypatch.chdir(ROOT)
    monkeypatch.setattr(symbolic, "execute", forbidden)
    monkeypatch.setattr(backend, "attach", forbidden)
    assert main(["check", "--wp-only", "--json", "--z3", "off"]) == 0
    report = json.loads(capsys.readouterr().out)
    assert report["modules"] == 47 and len(report["wp_checked"]) == 130
    assert not report["unmarked"] and not report["ir_unchecked"]
    for row in report["reports"]:
        assert row["wp_only"] and row["obligations"] == 0
        assert row["wp_checked"] == row["ir_checked"]
        assert row["ty"] == row["ruff"] == "passed"


@pytest.mark.parametrize(
    "source,rule",
    [
        ("def f(xs: list[int] = []): pass", "B006"),
        ("def f(): exec('pass')  # noqa: S102", "S102"),
        ("def f(): eval('1')", "S307"),
        ("def f():\n    global x\n    x = 1", "PLW0603"),
        ("def f():\n    global x", "PLW0602"),
        ("def f():\n    nonlocal x", "unsafe_binding"),
        ("from typing import *", "F403"),
        ("from typing import *\nx = Iterable", "F405"),
        ("try: f()\nexcept: pass", "E722"),
        ("try: f()\nexcept Exception: pass", "S110"),
        ("def f(): pass  # type: ignore", "PGH003"),
        ("from typing import Any as T\ndef f(x:T): return x", "unsafe_binding"),
        ("import typing as t\ndef f(x:int): return t.cast(int,x)", "unsafe_binding"),
        (
            "from typing import cast as c\ndef f(x:int): return c(int,x)",
            "unsafe_binding",
        ),
    ],
)
def test_shield_diagnostics(tmp_path, capsys, source, rule):
    path = tmp_path / "unsafe.py"
    path.write_text(source + "\n")
    assert main(["check", str(path), "--json", "--wp-only"]) != 0
    report = json.loads(capsys.readouterr().out)
    row = next(d for d in report["diagnostics"] if d["kind"] == rule)
    assert row["line"] and row["hint"] and row["message"] and "function" in row


def test_refined_parameters_and_disjoint_identity():
    api = runpy.run_path(str(EXAMPLE))
    assert api["remaining_percent"](100) == 0
    assert api["first_item"]([8]) == 8
    queue = [2] * 7
    assert api["add_ticket"](queue, 1) is queue and len(queue) == 8
    for name, args in [
        ("remaining_percent", (-1,)),
        ("remaining_percent", (101,)),
        ("first_item", ([],)),
        ("add_ticket", (queue, 1)),
        ("add_ticket", ([], 0)),
    ]:
        with pytest.raises(ContractError):
            api[name](*args)
    with pytest.raises(TypeError):
        api["remaining_percent"](True)
    move = api["transfer_between"]
    src = [4]
    with pytest.raises(ContractError, match="distinct"):
        move(src, src, 1)
    with pytest.raises(ContractError):
        move(src, dst=src, amount=1)
    with pytest.raises(ContractError):
        move(src, [0], 5)
    with pytest.raises(ContractError):
        move([], [0], 1)
    assert src == [4]
    dst = src.copy()
    assert move(src, dst, 1) == 5 and src == [3] and dst == [5]


@pytest.mark.parametrize(
    "old,new,name",
    [
        ("return 100 - used", "return 101 - used", "remaining_percent"),
        ("queue.append(ticket)", "", "add_ticket"),
        ("dst[0] += amount", "dst[0] -= amount", "transfer_between"),
        (
            "Field(min_length=1)],\n    amount",
            "Field(max_length=2)],\n    amount",
            "transfer_between",
        ),
    ],
)
def test_kernel_rejects_bad_refinements(old, new, name):
    assert old in SOURCE
    report, _ = check_source(SOURCE.replace(old, new), wp_only=True, z3_mode="off")
    assert report["status"] == "unknown" and "failed_goal" in report, report
    row = report["diagnostics"][0]
    assert row["kind"] == "wp_obligation" and row["function"] == name and row["line"]


def test_dict_cells_and_kernel_separation(tmp_path):
    source = """from pyrattle_verify import verified,ensures
@verified
@ensures(lambda a,b,n:a["amount"]==n and b["amount"]==n+1)
def assign(a:dict[str,int],b:dict[str,int],n:int)->int:
    a["amount"]=n
    b["amount"]=n+1
    return b["amount"]
"""
    path = tmp_path / "proof.antt"
    report, _ = check_source(source, path, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["effects"]["assign"]["b"]["may_write_keys"] == ["amount"]
    proof = path.read_text()
    assert "zero ≢ (suc 0)" in proof
    bad = proof.replace("zero ≢ (suc 0)", "zero ≢ zero")
    assert prove(bad, report["declarations"])["status"] != "proven"
    py = tmp_path / "pairs.py"
    py.write_text(source)
    assign = runpy.run_path(str(py))["assign"]
    obj = {}
    with pytest.raises(ContractError):
        assign(obj, obj, 5)
    assert obj == {}


@pytest.mark.parametrize("z3", ["on", "off"])
@pytest.mark.parametrize("direct", [True, False])
def test_contradiction_has_no_proof_or_fake_witness(tmp_path, capsys, z3, direct):
    if z3 == "on":
        pytest.importorskip("z3")
    file = tmp_path / "empty.py"
    file.write_text("""from pyrattle_verify import requires, ensures
@requires(lambda x: x > 10)
@requires(lambda x: x < 5)
@ensures(lambda result: result == 9)
def vacuous(x:int)->int:
    return x
""")
    assert (
        main(
            ["check", str(file), "--json", "--z3", z3]
            + (["--wp-only"] if direct else [])
        )
        == 1
    )
    report = json.loads(capsys.readouterr().out)
    assert report["status"] == "inconsistent"
    assert report["evidence"] == ("kernel_contradiction" if z3 == "off" else "z3_unsat")
    row = report["diagnostics"][0]
    assert row["kind"] == "contradictory_requires" and row["function"] == "vacuous"
    assert row["line"] == 5 and row["hint"] and "counterexample" not in row


def test_directory_strict_include_and_glob(tmp_path, capsys):
    cfg = tmp_path / "pyproject.toml"
    cfg.write_text(
        '[tool.pyrattle]\ninclude=["app/**/*.py"]\nstrict=true\nwp_only=true\n'
    )
    folder = tmp_path / "app"
    folder.mkdir()
    (folder / "fine.py").write_text(SOURCE)
    (tmp_path / "elsewhere.py").write_text("eval('1')")
    (tmp_path / "vendor/.ignored").mkdir(parents=True)
    command = ["check", str(tmp_path), "--json", "--z3", "off"]
    assert main(command) == 0
    report = json.loads(capsys.readouterr().out)
    assert not report["excluded"]
    assert report["wp_only"] and report["modules"] == 1 and not report["ir_unchecked"]
    (folder / "unmarked.py").write_text("def f(x:int)->int: return x")
    assert main(command) == 2
    report = json.loads(capsys.readouterr().out)
    assert report["diagnostics"][0]["path"] == "app/unmarked.py"
    cfg.write_text('[tool.pyrattle]\ninclude=["unmatched/*.py"]\n')
    assert main(command) == 2
    assert (
        json.loads(capsys.readouterr().out)["diagnostics"][0]["kind"] == "configuration"
    )


def test_diagnostic_includes_concrete_counterexample(capsys):
    assert (
        main(["check", str(ROOT / "examples/broken.py"), "--json", "--z3", "off"]) == 1
    )
    report = json.loads(capsys.readouterr().out)
    row = report["diagnostics"][0]
    assert row["function"] == "refund" and row["line"] and row["hint"]
    assert row["counterexample"]["inputs"] == report["inputs"]


def test_wp_only_decision_warning_is_structured():
    decision = (
        (ROOT / "examples/payment.py")
        .read_text()
        .replace("result\n        == (", "not result\n        or (")
    )
    report, _ = check_source(decision, wp_only=True, z3_mode="off")
    assert report["status"] == "proven" and not report["obligations"]
    (warning,) = report["diagnostics"]
    assert (
        warning["kind"] == "one-way-decision" and warning["function"] == "can_confirm"
    )
    assert warning["line"] and warning["hint"] and warning["message"]


def test_reject_empty_quantified_domain_even_without_z3():
    source = """from pyrattle_verify import requires, ensures
@requires(lambda items: len(items) > 0)
@requires(lambda items: all(x < 0 for x in items))
@requires(lambda items: all(x >= 0 for x in items))
@ensures(lambda result: result > 0)
def impossible(items: list[int]) -> int:
    return 0
"""
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert (
        report["status"] == "inconsistent"
        and report["evidence"] == "kernel_contradiction"
    ), report


def test_disjoint_witness_uses_each_parameters_shape():
    source = """from pyrattle_verify import verified, ensures, requires
@verified
@requires(lambda a, b: len(a) == 1 and len(b) == 2)
@ensures(lambda a, b, n: a[0] == n and b[1] == n + 1)
def assign(a: list[int], b: list[int], n: int) -> int:
    a[0] = n
    b[1] = n + 1
    return b[1]
"""
    report, functions = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert functions[0].info.witness({"a.0": 4, "b.0": 3, "b.1": 2, "n": 1}) == {
        "a": [4],
        "b": [3, 2],
        "n": 1,
    }
