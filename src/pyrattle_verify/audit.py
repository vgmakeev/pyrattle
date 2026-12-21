"""Strict, source-only contract audit. Never import or execute the target."""

import ast
import subprocess
from collections import Counter
from collections.abc import Iterator
from copy import copy
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from .backend import check_source, prove
from .frontend import Function, comparison
from .suggestions import suggest
from .witnesses import search, solver_module

# A failed search is deliberately distinct from proof of equivalence.
MAX_PATH_PAIRS = 64
ARITHMETIC: dict[type[ast.operator], type[ast.operator]] = {
    ast.Add: ast.Sub,
    ast.Sub: ast.Add,
    ast.Mult: ast.Add,
}
COMPARISONS: dict[type[ast.cmpop], type[ast.cmpop]] = {
    ast.Lt: ast.LtE,
    ast.LtE: ast.Lt,
    ast.Gt: ast.GtE,
    ast.GtE: ast.Gt,
    ast.Eq: ast.NotEq,
    ast.NotEq: ast.Eq,
    ast.Is: ast.IsNot,
    ast.IsNot: ast.Is,
    ast.In: ast.NotIn,
    ast.NotIn: ast.In,
}


@dataclass(frozen=True)
class Edit:
    kind: str
    node: ast.expr | ast.stmt
    replacement: ast.expr | ast.stmt

    def describe(self):
        before, after = ast.unparse(self.node), ast.unparse(self.replacement)
        if self.kind in {"swap-assignments", "swap-calls"}:
            before, after = f"{before} / {after}", f"{after} / {before}"
        elif self.kind == "drop-call":
            after = "<removed>"
        return {
            "kind": self.kind,
            "line": self.node.lineno,
            "before": before,
            "after": after,
        }

    def apply(self, source: str) -> str:
        if self.kind == "drop-call":
            node = self.node
            assert node.end_lineno is not None
            lines = source.encode().split(b"\n")
            del lines[node.lineno - 1 : node.end_lineno]
            return b"\n".join(lines).decode()
        if self.kind in {"swap-assignments", "swap-calls"}:
            # Replace the later statement first to preserve the first offset.
            source = Edit("replace", self.replacement, self.node).apply(source)
        # CPython source columns are UTF-8 byte offsets. Keep the module,
        # annotations, decorators and all unrelated statements untouched.
        node = self.node
        lines = source.encode().split(b"\n")
        text = ast.unparse(self.replacement)
        if isinstance(node, ast.expr):
            text = f"({text})"
        assert node.end_lineno is not None and node.end_col_offset is not None
        first, last = node.lineno - 1, node.end_lineno - 1
        lines[first : last + 1] = [
            lines[first][: node.col_offset]
            + text.encode()
            + lines[last][node.end_col_offset :]
        ]
        return b"\n".join(lines).decode()


def edits(node: ast.AST, boolean: bool) -> Iterator[Edit]:
    match node:
        case (
            ast.Assert()
            | ast.Expr(value=ast.Call(func=ast.Name(id="invariant" | "decreases")))
        ):
            return
        case ast.Break():
            yield Edit("continue", node, ast.Continue())
        case ast.Continue():
            yield Edit("break", node, ast.Break())
        case ast.BoolOp(values=parts):
            for i in range(len(parts)):
                rest = parts[:i] + parts[i + 1 :]
                yield Edit(
                    "drop-condition",
                    node,
                    rest[0] if len(rest) == 1 else ast.BoolOp(op=node.op, values=rest),
                )
        case ast.Compare(ops=ops):
            for i, op in enumerate(ops):
                if type(op) in COMPARISONS:
                    changed = copy(node)
                    changed.ops = ops.copy()
                    changed.ops[i] = COMPARISONS[type(op)]()
                    yield Edit("comparison", node, changed)
        case ast.UnaryOp(op=ast.Not() | ast.USub()):
            yield Edit("remove-negation", node, node.operand)
        case ast.Call(func=ast.Name(), args=[ast.Call() as inner], keywords=[]):
            yield Edit("bypass-wrapper", node, inner)
        case ast.Call(args=[a, b], keywords=[]):
            if ast.dump(a) != ast.dump(b):
                changed = copy(node)
                changed.args = [b, a]
                yield Edit("swap-arguments", node, changed)
        case ast.If() | ast.IfExp():
            for value in (False, True):
                yield Edit("force-branch", node.test, ast.Constant(value=value))
        case ast.Constant(value=n) if type(n) is int:
            yield Edit("boundary", node, ast.Constant(value=n - 1 if n > 0 else n + 1))
        case _:
            pass
    if isinstance(node, (ast.BinOp, ast.AugAssign)) and type(node.op) in ARITHMETIC:
        changed = copy(node)
        changed.op = ARITHMETIC[type(node.op)]()
        yield Edit("operator", node, changed)
    if isinstance(node, ast.BoolOp):
        changed = copy(node)
        changed.op = ast.Or() if isinstance(node.op, ast.And) else ast.And()
        yield Edit("operator", node, changed)
    for child in ast.iter_child_nodes(node):
        yield from edits(child, boolean)
    if isinstance(node, ast.Return) and node.value is not None:
        for value in (False, True) if boolean else (0, 1):
            if not isinstance(node.value, ast.Constant) or node.value.value != value:
                yield Edit("constant-return", node.value, ast.Constant(value=value))


def _is_effect_call(stmt: ast.stmt) -> bool:
    if not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
        return False
    return not (
        isinstance(stmt.value.func, ast.Name)
        and stmt.value.func.id in {"invariant", "decreases"}
    )


def typed_edits(stmt, boolean, domain):
    """Keep replacement values inside the declared enum or decimal carrier."""
    from .models.decimal import Fixed
    from .models.enums import Tags

    for edit in edits(stmt, boolean):
        if edit.kind != "constant-return":
            yield edit
        elif isinstance(domain, Tags):
            if (
                isinstance(edit.replacement, ast.Constant)
                and edit.replacement.value == 0
            ):
                for value in domain.members:
                    replacement = (
                        ast.Constant(value)
                        if domain.name == "Literal"
                        else ast.Attribute(
                            ast.Name(domain.name, ast.Load()), str(value), ast.Load()
                        )
                    )
                    yield Edit("variant-return", edit.node, replacement)
        elif isinstance(domain, Fixed) and isinstance(edit.replacement, ast.Constant):
            yield Edit(
                edit.kind,
                edit.node,
                ast.Call(
                    ast.Name("Decimal", ast.Load()),
                    [ast.Constant(str(edit.replacement.value))],
                    [],
                ),
            )
        else:
            yield edit


def mutations(node: ast.FunctionDef, boolean: bool, domain=None):
    for a, b in zip(node.body, node.body[1:], strict=False):
        if (
            isinstance(a, ast.Assign)
            and isinstance(b, ast.Assign)
            and ast.dump(a) != ast.dump(b)
        ):
            yield Edit("swap-assignments", a, b)
        elif _is_effect_call(a) and _is_effect_call(b) and ast.dump(a) != ast.dump(b):
            yield Edit("swap-calls", a, b)
    seen = set()
    for stmt in node.body:
        if len(node.body) > 1 and _is_effect_call(stmt):
            drop = Edit("drop-call", stmt, ast.Pass())
            key = (
                drop.node.lineno,
                drop.node.col_offset,
                drop.node.end_lineno,
                drop.node.end_col_offset,
                ast.dump(drop.replacement),
            )
            if key not in seen:
                seen.add(key)
                yield drop
        for edit in typed_edits(stmt, boolean, domain):
            key = (
                edit.node.lineno,
                edit.node.col_offset,
                edit.node.end_lineno,
                edit.node.end_col_offset,
                ast.dump(edit.replacement),
            )
            if key not in seen and key[-1] != ast.dump(edit.node):
                seen.add(key)
                yield edit


def paths(fn: Function):
    """Only compare paths with no abstract loop, frame or call symbols."""
    return list(
        dict.fromkeys(
            (facts, value)
            for facts, value in fn.returns
            if not value.symbols and not any(t.symbols for t in facts)
        )
    )


def difference(original: Function, changed: Function, solver):
    if original.names != changed.names or original.info != changed.info:
        return {"status": "inconclusive", "reason": "different input encodings"}
    left, right = paths(original), paths(changed)
    if not left or not right:
        return {
            "status": "inconclusive",
            "reason": "no comparable concrete return paths",
        }
    names = [f"x{i}" for i in range(len(original.names))]
    pairs = 0
    for a, old in left:
        for b, new in right:
            if old == new:
                continue
            pairs += 1
            if pairs > MAX_PATH_PAIRS:
                return {"status": "inconclusive", "reason": "path pair budget reached"}
            facts = list(dict.fromkeys([*original.inputs, *changed.inputs, *a, *b]))
            equal = comparison(old, ast.Eq, new)
            _, env = search(names, facts, equal, solver)
            if env is None:
                continue
            before, after = old.evaluate(env), new.evaluate(env)
            if before == after or not all(f.evaluate(env) for f in facts):
                return {"status": "inconclusive", "reason": "witness replay failed"}
            witness = original.info.witness(
                {k: env[x] for k, x in zip(original.names, names, strict=True)}
            )
            if original.info.boolean:
                before, after = bool(before), bool(after)
            return {
                "status": "weak_spec",
                "inputs": witness,
                "original": before,
                "mutant": after,
            }
    return {"status": "inconclusive", "reason": "no differing return found"}


def trial(source: str, edit: Edit, fn: Function, mode: str, solver, siblings=()):
    try:
        report, functions = check_source(
            edit.apply(source), z3_mode=mode, require_ir=True, siblings=siblings
        )
        if report["status"] == "proven":
            if edit.kind in {"drop-call", "swap-calls"}:
                return {
                    "status": "survived",
                    "reason": "The verified contract permits this change to the call sequence.",
                }
            changed = next(f for f in functions if f.node.name == fn.node.name)
            return difference(fn, changed, solver)
        if report["status"] == "disproven":
            return {
                "status": "detected",
                "failure": report["function"],
                "obligation": report["obligation"],
                "inputs": report["inputs"],
            }
        if report.get("kind") == "wp_obligation" and "failed_goal" in report:
            return {
                "status": "wp_rejected",
                "failure": report["function"],
                "failed_goal": report["failed_goal"],
                "obligation": report["kind"],
                "reason": report.get("reason", "WP proof rejected"),
            }
        return {
            "status": "inconclusive",
            "reason": report.get("reason", report["status"]),
        }
    except (ValueError, SyntaxError, RecursionError) as exc:
        return {"status": "inconclusive", "reason": str(exc)}
    except (OSError, subprocess.TimeoutExpired) as exc:
        return {"status": "inconclusive", "reason": str(exc)}


def controls(proof: str, count: int):
    # Distinguish a proof rejection from a missing engine or a timeout.
    if prove(proof, count)["status"] != "proven":
        return "replay_failed"
    # The last proof may span several lines with nested let bindings.
    # Replace the body at the equation for the final goal, before those lets.
    prefix, goal, clause = proof.rpartition(f"\ngoal{count - 1} ")
    binders, equals, _ = clause.partition(" =")
    if not goal or not equals or "\n" in binders or ":" in binders:
        return "inconclusive"
    corrupt = prove(f"{prefix}{goal}{binders} = of_nat 0\n", count)
    if corrupt["status"] == "proven":
        return "invalid_proof_accepted"
    if corrupt.get("failed_goal") != count - 1:
        return "inconclusive"
    bad = proof + f"\ngoal{count} : (x : ℤ) → x < x\ngoal{count} x = omega linear\n"
    result = prove(bad, count + 1)
    if result["status"] == "proven":
        return "false_theorem_accepted"
    return "passed" if result.get("failed_goal") == count else "inconclusive"


def audit(source: str, mode: str, limit: int, *, siblings=()):
    with TemporaryDirectory(prefix="pyrattle-audit-") as folder:
        file = Path(folder) / "Lib.antt"
        report, functions = check_source(
            source, file, z3_mode=mode, require_ir=True, siblings=siblings
        )
        result = {"baseline": report, "coverage_required": "whole-function"}
        if report["status"] != "proven":
            return {
                **result,
                "status": report["status"],
                "reason": report.get(
                    "reason", "Original module did not pass strict verification"
                ),
            }
        control = controls(file.read_text(encoding="utf-8"), report["declarations"])
    result["proof_control"] = control
    if control != "passed":
        return {
            **result,
            "status": "unsound"
            if control in {"false_theorem_accepted", "invalid_proof_accepted"}
            else "incomplete",
            "reason": control,
        }
    solver = solver_module(mode)
    definitions = {
        n.name: n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef)
    }
    audited = []
    totals = Counter()
    for fn in functions:
        name = fn.node.name
        rows = []
        attempted = []
        truncated = False
        domain = fn.info.boundary.slots.get("result") if fn.info.boundary else None
        for edit in mutations(definitions[name], fn.info.boolean, domain):
            if len(rows) >= limit:
                truncated = True
                break
            attempted.append(edit.apply)
            rows.append(
                {
                    **edit.describe(),
                    **trial(source, edit, fn, mode, solver, siblings),
                }
            )
        counts = Counter(row["status"] for row in rows)
        totals.update(counts)
        status = "no_findings"
        if not rows or truncated or counts["inconclusive"] or counts["unsupported"]:
            status = "incomplete"
        if counts["weak_spec"] or counts["survived"]:
            status = "weak_spec"
        definition = definitions[name]
        posts = [
            dec.args[0]
            for dec in definition.decorator_list
            if isinstance(dec, ast.Call)
            and isinstance(dec.func, ast.Name)
            and dec.func.id == "ensures"
        ]
        mentioned = {
            n.id for post in posts for n in ast.walk(post) if isinstance(n, ast.Name)
        }
        missing = (
            [
                k
                for k in fn.info.parameters
                if k not in mentioned and "old_" + k not in mentioned
            ]
            if posts
            else []
        )
        audited.append(
            {
                "function": name,
                "inputs_not_in_postconditions": missing,
                "status": status,
                "truncated": truncated,
                "counts": dict(counts),
                "mutations": rows,
            }
        )
        if counts["weak_spec"]:
            audited[-1]["suggestion"] = suggest(
                source, definition, fn, paths(fn), rows, attempted, mode, siblings
            )
    status = "no_findings"
    if not audited or any(row["status"] == "incomplete" for row in audited):
        status = "incomplete"
    if totals["weak_spec"] or totals["survived"]:
        status = "weak_spec"
    return {
        **result,
        "status": status,
        "counts": dict(totals),
        "functions": audited,
        "max_mutants_per_function": limit,
        "assumptions": [
            "Python source to IR translation",
            "AnTT kernel and native extensions",
            *report.get("assumptions", []),
        ],
        "scope": "Modeled return differences and verified changes to call sequences. No application code executed.",
    }
