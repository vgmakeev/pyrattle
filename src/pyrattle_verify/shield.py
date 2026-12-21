"""Isolated Ruff pass and structured diagnostics shared by check and audit."""

import ast
import json
import re
import subprocess
from importlib import import_module

# Ruff uses E722 for the bare-except check formerly called B001.
RULES = "B006,S102,S307,PLW0603,PLW0602,F403,F405,E722,S110,PGH003"


def lint(source: str, tree: ast.Module):
    try:
        binary = import_module("ruff").find_ruff_bin()
        run = subprocess.run(
            [
                binary,
                "check",
                "--isolated",
                "--no-cache",
                "--ignore-noqa",
                "--select",
                RULES,
                "--output-format",
                "json",
                "--stdin-filename",
                "checked.py",
                "-",
            ],
            input=source,
            capture_output=True,
            encoding="utf-8",
            timeout=30,
            check=False,
        )
        rows = json.loads(run.stdout)
        if (
            run.returncode not in (0, 1)
            or not isinstance(rows, list)
            or bool(rows) != bool(run.returncode)
        ):
            raise ValueError("invalid Ruff verdict")
        problems = [
            {
                "rule": row["code"],
                "line": row["location"]["row"],
                "column": row["location"]["column"],
                "message": row["message"],
            }
            for row in rows
        ]
    except (
        ImportError,
        OSError,
        subprocess.TimeoutExpired,
        ValueError,
        KeyError,
        TypeError,
        AttributeError,
    ) as exc:
        return {
            "status": "unknown",
            "stage": "ruff",
            "reason": f"Ruff could not check this module. Install pyrattle-verify[verify]. {exc}",
        }
    for node in ast.walk(tree):
        reason = None
        if isinstance(node, (ast.Global, ast.Nonlocal)):
            reason = "Global and nonlocal bindings are outside the verified function."
        if (
            isinstance(node, ast.ImportFrom)
            and node.module in {"typing", "typing_extensions"}
            and any(a.name in {"cast", "Any"} for a in node.names)
            or isinstance(node, ast.Attribute)
            and node.attr in {"Any", "cast"}
            or isinstance(node, ast.Name)
            and node.id in {"Any", "cast"}
        ):
            reason = (
                "Use concrete types and checked conversions instead of Any or cast."
            )
        if (
            reason
            and isinstance(node, (ast.stmt, ast.expr))
            and not any(r["line"] == node.lineno for r in problems)
        ):
            problems.append(
                {
                    "rule": "unsafe_binding",
                    "line": node.lineno,
                    "column": node.col_offset + 1,
                    "message": reason,
                }
            )
    if problems:
        return {
            "status": "unsupported",
            "stage": "ruff",
            "reason": "Unsafe Python constructs",
            "diagnostics": problems,
        }
    return None


_HINTS = {
    "survived": "Check equivalence first. Constrain the intended return, effect or call order.",
    "contradictory_requires": "Find an input satisfying all preconditions and Field bounds together.",
    "disproven": "Replay the counterexample against the original contract and inspect the implementation.",
    "wp_obligation": "Check return bounds, postconditions and safe access on every branch.",
    "unknown": "Inspect the failed proof, loop invariants and callee guarantees.",
    "ty": "Use concrete annotations and correct the reported type mismatch.",
    "ruff": "Remove the unsafe construct. Suppressions do not bypass this gate.",
    "audit_incomplete": "Inspect unsupported edits or raise --max-mutants if truncated.",
    "weak_spec": "Review surviving mutations and state the intended result and effects.",
    "unsupported": "Use a supported form or isolate external work outside the checked module.",
}


def audit_diagnostics(functions):
    for fn in functions:
        for edit in fn["mutations"]:
            status = edit["status"]
            if status == "survived":
                yield {
                    "function": fn["function"],
                    "line": edit["line"],
                    "kind": status,
                    "message": f"{edit['kind']} survived verification of {edit['before']}. {edit['reason']}",
                }
                continue
            if status not in {"weak_spec", "unsupported", "inconclusive"}:
                continue
            finding = {
                "function": fn["function"],
                "line": edit["line"],
                "kind": "weak_spec" if status == "weak_spec" else "audit_incomplete",
                "message": f"{status} mutation from {edit['before']} to {edit['after']}",
            }
            if status == "weak_spec":
                finding["counterexample"] = {
                    k: edit[k]
                    for k in ("inputs", "original", "mutant", "projection", "encoding")
                    if k in edit
                }
            yield finding
        if fn["truncated"] or not fn["mutations"]:
            yield {
                "function": fn["function"],
                "kind": "audit_incomplete",
                "message": "Mutation limit reached"
                if fn["truncated"]
                else "No candidate mutations",
            }


def diagnose(report, tree=None):
    if "reports" in report:
        rows = [
            dict(d, path=row.get("path"))
            for row in report["reports"]
            for d in diagnose(row)["diagnostics"]
        ]
        if rows:
            report["diagnostics"] = rows
            return report
    if "diagnostics" in report and all("hint" in d for d in report["diagnostics"]):
        return report
    status = report["status"]
    reason = report.get("reason", report.get("obligation", status))
    stage = report.get("stage", status)
    items = list(report.get("diagnostics", [])) + list(report.get("warnings", []))
    if "baseline" in report:
        items.extend(report["baseline"].get("diagnostics", []))
        items.extend(audit_diagnostics(report.get("functions", [])))
    if not items and status not in {"proven", "no_findings"}:
        items.append({})
    rows = []
    for d in items:
        kind = d.get("kind", d.get("rule", report.get("kind", status)))
        line = d.get("line", report.get("line"))
        if line is None and (found := re.search(r"line (\d+)", reason)):
            line = int(found[1])
        fn = d.get("function", report.get("function"))
        if tree is not None and line and fn is None:
            fn = next(
                (
                    n.name
                    for n in tree.body
                    if isinstance(n, ast.FunctionDef)
                    and (n.decorator_list or [n])[0].lineno
                    <= line
                    <= (n.end_lineno or n.lineno)
                ),
                None,
            )
        row = {
            "rule": kind,
            "column": 1,
            "contract": False,
            "kind": kind,
            "function": fn,
            "line": line,
            "message": reason,
            "hint": _HINTS.get(
                kind,
                _HINTS.get(
                    stage, "Review the contract and the reported source location."
                ),
            ),
            **d,
        }
        if "inputs" in report and not report.get("abstract_state"):
            row["counterexample"] = {
                k: report[k] for k in ("inputs", "result") if k in report
            }
        if "rejected_match" in d:
            row["counterexample"] = {"inputs": d["rejected_match"]}
        if "antt_witness" in report and kind == "wp_obligation":
            row["antt_witness"] = report["antt_witness"]
        rows.append(row)
    report["diagnostics"] = rows
    return report
