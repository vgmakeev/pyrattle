"""Public command tests for a strict, non-executing mutation audit."""

import ast
import json
from pathlib import Path

import pytest

from pyrattle_verify.audit import mutations
from pyrattle_verify.backend import check_source
from pyrattle_verify.cli import main

EX = Path(__file__).resolve().parents[1] / "examples"
HEADER = "from pyrattle_verify import ensures\n"
WEAK = (
    HEADER
    + """@ensures(lambda result: 0 <= result <= 10)
def fee(сумма: int) -> int:
    return 0 if сумма >= 100 else 5
"""
)


def run(path, capsys, status, *flags):
    assert main(["audit", str(path), "--z3", "off", "--json", *flags]) == status
    return json.loads(capsys.readouterr().out)


def test_weak_contract_exhibits_a_distinguishing_input(tmp_path, capsys):
    file = tmp_path / "fee.py"
    file.write_text(WEAK)
    report = run(file, capsys, 1)
    assert file.read_text() == WEAK
    assert report["baseline"]["status"] == "proven"
    assert report["proof_control"] == "passed"
    assert report["status"] == "weak_spec"
    (fn,) = report["functions"]
    assert fn["inputs_not_in_postconditions"] == ["сумма"]
    (change,) = [m for m in fn["mutations"] if m["kind"] == "comparison"]
    assert change["status"] == "weak_spec"
    assert change["inputs"] == {"сумма": 100}
    assert (change["original"], change["mutant"]) == (0, 5)
    assert any(
        d["kind"] == "weak_spec"
        and d["function"] == "fee"
        and d["counterexample"]
        == {"inputs": {"сумма": 100}, "original": 0, "mutant": 5}
        for d in report["diagnostics"]
    )
    suggestion = fn["suggestion"]
    assert suggestion["status"] == "proven" and suggestion["review_required"]
    assert suggestion["covered"] == suggestion["total"] == fn["counts"]["weak_spec"]
    assert suggestion["insert_before_line"] == 3
    rules = suggestion["decorators"]
    assert len(rules) == 2
    assert all(rule.startswith("@ensures(lambda сумма, result:") for rule in rules)
    upgraded = WEAK.replace("def fee", "\n".join([*rules, "def fee"]))
    checked, _ = check_source(upgraded, z3_mode="off", require_ir=True)
    assert checked["status"] == "proven"
    rejected = suggestion["rejected_mutations"]
    assert {r["mutation"] for r in rejected} == {
        i for i, m in enumerate(fn["mutations"], 1) if m["status"] == "weak_spec"
    }
    hit = next(r for r in rejected if fn["mutations"][r["mutation"] - 1] == change)
    assert hit["inputs"] == {"сумма": 100} and hit["result"] == 5
    assert 1 <= hit["decorator"] <= len(rules)


def test_complete_detection_and_partial_scan_have_distinct_codes(tmp_path, capsys):
    path = tmp_path / "identity.py"
    path.write_text(
        HEADER
        + """@ensures(lambda result, x: result == x)
def ident(x: int) -> int:
    return x
"""
    )
    report = run(path, capsys, 0)
    assert report["status"] == "no_findings"
    assert report["counts"] == {"detected": 2}
    assert "suggestion" not in report["functions"][0]
    limited = run(path, capsys, 2, "--max-mutants", "1")
    assert limited["functions"][0]["truncated"]
    assert limited["status"] == "incomplete"


def test_equivalent_return_is_not_reported_as_a_weakness(tmp_path, capsys):
    path = tmp_path / "zero.py"
    path.write_text(
        HEADER
        + """@ensures(lambda result: result == 0)
def zero(x: int) -> int:
    return x - x
"""
    )
    report = run(path, capsys, 2)
    assert report["counts"] == {"detected": 2, "inconclusive": 1}
    assert report["status"] == "incomplete"


def test_directory_preserves_skips_and_baseline_failures(tmp_path, capsys):
    (tmp_path / "broken.py").write_text((EX / "broken.py").read_text())
    (tmp_path / "ignored.py").write_text('raise RuntimeError("never execute")')
    (tmp_path / "weak.py").write_text(WEAK)
    result = run(tmp_path, capsys, 1, "--max-mutants", "1")
    assert result["unmarked"] == ["ignored.py"]
    broken, weak = result["reports"]
    assert broken["baseline"]["status"] == "disproven"
    assert "functions" not in broken
    assert weak["status"] == "weak_spec"
    assert result["counts"] == {"weak_spec": 1}
    assert result["truncated"]


def test_never_execute_marked_source(tmp_path, capsys):
    marker = tmp_path / "executed"
    path = tmp_path / "module.py"
    path.write_text(WEAK + f"open({str(marker)!r}, 'w').close()\n")
    report = run(path, capsys, 2)
    assert report["status"] == "unsupported"
    assert not marker.exists()


@pytest.mark.parametrize(
    "args", [["--paths-only"], ["--emit", "proof.antt"], ["--max-mutants", "0"]]
)
def test_audit_rejects_incompatible_options(args):
    with pytest.raises(SystemExit) as exc:
        main(["audit", *args])
    assert exc.value.code == 2


def test_contracts_and_loop_annotations_are_not_mutated():
    source = (EX / "transfer.py").read_text()
    original = ast.parse(source)
    for f in original.body:
        if not isinstance(f, ast.FunctionDef):
            continue
        for change in mutations(f, False):
            modified = ast.parse(change.apply(source))
            assert [
                ast.dump(n)
                for n in ast.walk(original)
                if isinstance(n, (ast.Assert, ast.Expr, ast.Lambda))
            ] == [
                ast.dump(n)
                for n in ast.walk(modified)
                if isinstance(n, (ast.Assert, ast.Expr, ast.Lambda))
            ]


def test_swap_keeps_the_original_contract_and_relative_offsets():
    source = (
        HEADER
        + """@ensures(lambda result: result >= 0)
def shipping(cost: int) -> int:
    cost = cost + 1
    cost = cost * 2
    return cost
"""
    )
    node = ast.parse(source).body[-1]
    assert isinstance(node, ast.FunctionDef)
    edit = next(mutations(node, False))
    assert edit.kind == "swap-assignments"
    assert edit.apply(source) == source.replace(
        "cost = cost + 1\n    cost = cost * 2", "cost = cost * 2\n    cost = cost + 1"
    )


def test_boolean_converse_is_checked_in_both_directions(tmp_path, capsys):
    path = tmp_path / "decision.py"
    source = (
        HEADER
        + """@ensures(
    lambda x, result: not result or x >= 0
)
def accept(x: int) -> bool:
    return x >= 0
"""
    )
    path.write_text(source)
    report = run(path, capsys, 1, "--max-mutants", "1")
    (fn,) = report["functions"]
    proposal = fn["suggestion"]
    assert proposal["status"] == "proven"
    assert proposal["replace_lines"] == [2, 4]
    assert proposal["decorators"] == ["@ensures(lambda x, result: result == (x >= 0))"]
    assert proposal["rejected_mutations"] == [
        {"mutation": 1, "decorator": 1, "inputs": {"x": 0}, "result": False}
    ]
    assert path.read_text() == source


def test_no_converse_if_it_rejects_the_original(tmp_path, capsys):
    path = tmp_path / "restrictive.py"
    path.write_text(
        HEADER
        + """@ensures(lambda x, result: not result or x >= 0)
def accept(x: int) -> bool:
    return x > 0
"""
    )
    report = run(path, capsys, 1, "--max-mutants", "1")
    (fn,) = report["functions"]
    assert fn["suggestion"]["status"] == "inconclusive"
    assert "decorators" not in fn["suggestion"]


def test_guard_does_not_hide_unconstrained_returns(tmp_path, capsys):
    path = tmp_path / "partial.py"
    path.write_text(
        HEADER
        + """@ensures(lambda x, result: not (x > 0) or result == 1)
def fee(x: int) -> int:
    return 1 if x > 0 else 2
"""
    )
    report = run(path, capsys, 1, "--max-mutants", "2")
    (fn,) = report["functions"]
    detected, weak = fn["mutations"]
    assert detected["status"] == "detected"
    assert weak["status"] == "weak_spec" and weak["inputs"]["x"] <= 0
    assert (weak["original"], weak["mutant"]) == (2, 1)
    assert fn["suggestion"]["covered"] == 1


def test_protocol_call_mutations_generate_swap_and_drop_and_fail_wp():
    source = (EX / "framework_boundaries.py").read_text()
    tree = ast.parse(source)
    settle = next(
        n
        for n in tree.body
        if isinstance(n, ast.FunctionDef) and n.name == "settle_and_notify"
    )
    edits = list(mutations(settle, False))
    swaps = [e for e in edits if e.kind == "swap-calls"]
    drops = [e for e in edits if e.kind == "drop-call"]
    assert any(
        "commit_tx" in e.describe()["before"]
        and "notify_webhook" in e.describe()["before"]
        for e in swaps
    )
    drop_commit = next(e for e in drops if "commit_tx" in e.describe()["before"])
    swap_commit_notify = next(
        e
        for e in swaps
        if "commit_tx" in e.describe()["before"]
        and "notify_webhook" in e.describe()["before"]
    )
    for edit in (drop_commit, swap_commit_notify):
        report, _ = check_source(edit.apply(source), z3_mode="off", wp_only=True)
        assert report["status"] != "proven"
        assert any(d["kind"] == "wp_obligation" for d in report["diagnostics"])


PROTOCOL = """from typing import Protocol
from pyrattle_verify import requires, ensures, verified

class Session(Protocol):
    phase: int

    @requires(lambda self: self.phase == 0)
    @ensures(lambda self: self.phase == 1)
    def start(self) -> None: ...

    @requires(lambda self: self.phase == 1)
    @ensures(lambda self: self.phase == 2)
    def finish(self) -> None: ...

@verified
@requires(lambda session: session.phase == 0)
@ensures(lambda session, result: session.phase == 2 and result == 8)
def process(session: Session) -> int:
    session.start()
    session.finish()
    return 8
"""


@pytest.mark.parametrize("strong", [True, False])
def test_protocol_audit_effects(tmp_path, capsys, strong):
    file = tmp_path / "session.py"
    source = PROTOCOL
    if not strong:
        source = (
            source.replace("session.phase == 2 and ", "")
            .replace("    @requires(lambda self: self.phase == 1)\n", "")
            .replace("    @requires(lambda self: self.phase == 0)\n", "")
        )
    file.write_text(source)
    report = run(file, capsys, 0 if strong else 1)
    assert report["status"] == ("no_findings" if strong else "weak_spec")
    effects = [
        m
        for m in report["functions"][0]["mutations"]
        if m["kind"] in {"drop-call", "swap-calls"}
    ]
    assert len(effects) == 3
    assert {m["status"] for m in effects} == {"wp_rejected" if strong else "survived"}
    assert "inconclusive" not in report["counts"]
    if strong:
        assert all(
            m["obligation"] == "wp_obligation" and m["failed_goal"] >= 0
            for m in effects
        )
    else:
        assert sum(d["kind"] == "survived" for d in report["diagnostics"]) == 3
