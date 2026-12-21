"""Strict, source-only contract audit. Never import or execute the target."""

import ast
import itertools
import subprocess
from collections import Counter
from collections.abc import Iterator
from copy import copy
from dataclasses import dataclass, replace
from pathlib import Path
from tempfile import TemporaryDirectory

from .audit_views import inline_scalar_calls, views
from .backend import check_source, prove
from .frontend import Function, comparison
from .mutation_types import Carriers
from .optional_imports import parse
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
    keep_block: bool = False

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
        if self.kind == "drop-call" and not self.keep_block:
            node = self.node
            assert node.end_lineno is not None
            lines = source.encode().split(b"\n")
            if not lines[node.lineno - 1][: node.col_offset].strip() and not lines[
                node.end_lineno - 1
            ][node.end_col_offset :].strip().startswith(b";"):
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


def edits(node: ast.AST, types: Carriers) -> Iterator[Edit]:
    if node in types.literal_sites:
        return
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
        case ast.Call():
            if (
                not node.keywords
                and len(node.args) == 2
                and types.swappable(node, *node.args)
            ):
                changed = copy(node)
                changed.args = list(reversed(node.args))
                yield Edit("swap-arguments", node, changed)
            if (
                len(node.args) == 1
                and not node.keywords
                and isinstance(node.args[0], ast.Call)
                and types.kind(node) is not None
                and types.kind(node) == types.kind(node.args[0])
            ):
                yield Edit("bypass-wrapper", node, node.args[0])
            if isinstance(node.func, ast.Name) and node.func.id in {"min", "max"}:
                yield Edit(
                    "extremum",
                    node.func,
                    ast.Name("min" if node.func.id == "max" else "max", ast.Load()),
                )
            if (
                isinstance(node.func, ast.Attribute)
                and node.func.attr == "startswith"
                and node.args
            ):
                arg = node.args[0]
                if isinstance(arg, ast.Constant) and isinstance(arg.value, bytes):
                    yield Edit("prefix", arg, ast.Constant(arg.value + b"x"))
            for arg, replacement in types.arguments(node):
                yield Edit("argument", arg, replacement)
        case ast.If() | ast.IfExp():
            if not any(
                isinstance(n, (ast.Is, ast.IsNot))
                or isinstance(n, ast.Name)
                and n.id == "isinstance"
                for n in ast.walk(node.test)
            ):
                for value in (False, True):
                    yield Edit("force-branch", node.test, ast.Constant(value))
        case ast.Constant(value=n) if type(n) is int:
            yield Edit("boundary", node, ast.Constant(value=n - 1 if n > 0 else n + 1))
        case _:
            pass
    if (
        isinstance(node, (ast.BinOp, ast.AugAssign))
        and type(node.op) in ARITHMETIC
        and types.arithmetic(node)
    ):
        changed = copy(node)
        changed.op = ARITHMETIC[type(node.op)]()
        yield Edit("operator", node, changed)
    if isinstance(node, ast.BoolOp):
        changed = copy(node)
        changed.op = ast.Or() if isinstance(node.op, ast.And) else ast.And()
        yield Edit("operator", node, changed)
    for child in ast.iter_child_nodes(node):
        yield from edits(child, types)
    if isinstance(node, ast.Return) and node.value is not None:
        from .models.enums import Tags

        kind = "variant-return" if isinstance(types.domain, Tags) else "constant-return"
        for replacement in types.constants(types.result, result=True):
            yield Edit(kind, node.value, replacement)


def _is_effect_call(stmt: ast.stmt) -> bool:
    if not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
        return False
    return not (
        isinstance(stmt.value.func, ast.Name)
        and stmt.value.func.id in {"invariant", "decreases"}
    )


def _blocks(fn):
    for node in ast.walk(fn):
        for _, block in ast.iter_fields(node):
            if isinstance(block, list) and block and isinstance(block[0], ast.stmt):
                yield block


def _candidates(fn, types):
    for block in _blocks(fn):
        for a, b in itertools.pairwise(block):
            if ast.dump(a) == ast.dump(b):
                continue
            if isinstance(a, ast.Assign) and isinstance(b, ast.Assign):
                written = {
                    x.id
                    for x in ast.walk(a)
                    if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store)
                }
                if not any(
                    isinstance(x, ast.Name)
                    and x.id in written
                    and x.id not in types.names_at_entry
                    for x in ast.walk(b.value)
                ):
                    yield Edit("swap-assignments", a, b)
            elif _is_effect_call(a) and _is_effect_call(b):
                yield Edit("swap-calls", a, b)
        for stmt in block:
            if _is_effect_call(stmt):
                yield Edit("drop-call", stmt, ast.Pass(), keep_block=len(block) == 1)
    for stmt in fn.body:
        yield from edits(stmt, types)


def mutations(node: ast.FunctionDef, boolean: bool, domain=None, module=None):
    types = Carriers(node, module, boolean, domain)
    seen = set()
    for edit in _candidates(node, types):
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


def _comparison_paths(fn):
    """Re-use the scalar interpreter on pure WP projections for witness search only."""
    from .models.text import Text
    from .symbolic import execute

    if not fn.node.direct_wp:
        return paths(fn)
    info = fn.info
    if (
        info.ports
        or info.maps
        or info.rows
        or info.division
        or info.union
        or info.result_model
        or fn.node.callees
        or fn.node.rank
        or info.routed
        or info.validations
        or any(
            k not in info.records and kind != "int"
            for k, kind in info.parameters.items()
        )
        or any(p.universals for p in fn.node.requires)
        or info.boundary
        and any(isinstance(m, Text) for m in info.boundary.slots.values())
    ):
        return []
    # Never add postconditions as premises. The real baseline and mutant
    # have already passed the original, unmodified whole-function checks.
    shadow = Function(replace(fn.node, direct_wp=False, ensures=()))
    try:
        execute(shadow, {}, None)
    except (ValueError, KeyError, NotImplementedError):
        return []
    if shadow.inputs != fn.inputs or shadow.symbols:
        return []
    return paths(shadow)


def difference(original: Function, changed: Function, solver):
    symbolic = (
        original.node.direct_wp
        or changed.node.direct_wp
        or bool(original.symbols or changed.symbols)
    )
    fallback = {
        "status": "survived",
        "reason": "Verified symbolic edit without a concrete return witness. Check equivalence and the intended effects.",
    }
    alternatives = dict(views(changed))
    for label, left in views(original):
        if label not in alternatives:
            continue
        result = _compare(left, alternatives[label], solver)
        if result and (result["status"] == "weak_spec" or not symbolic):
            return {**result, **({"projection": label} if label else {})}
        if result and result["status"] == "inconclusive":
            fallback = result
    return fallback


def _compare(original, changed, solver):
    # Full layouts include generated AST objects and implementation-dependent
    # literals. Compare the input columns and domain instead of object identity.
    if (
        original.names != changed.names
        or original.info.parameters != changed.info.parameters
        or original.info.columns != changed.info.columns
        or original.info.boundary != changed.info.boundary
    ):
        return None
    left, right = _comparison_paths(original), _comparison_paths(changed)
    if not left or not right:
        return None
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
                **(
                    {"encoding": "projected integers"} if original.info.boundary else {}
                ),
                "original": before,
                "mutant": after,
            }
    if not (
        original.node.direct_wp
        or changed.node.direct_wp
        or original.symbols
        or changed.symbols
    ):
        return {"status": "inconclusive", "reason": "no differing return found"}
    return None


def trial(source: str, edit: Edit, fn: Function, mode: str, solver, siblings=()):
    try:
        mutant = edit.apply(source)
        report, functions = check_source(
            mutant, z3_mode=mode, require_ir=True, siblings=siblings
        )
        if "abstract_state" in report and "failed_goal" not in report:
            # A solver can stop at an unreachable abstract state before
            # kernel replay. Require actual rejection before crediting it.
            report, functions = check_source(
                mutant, z3_mode="off", require_ir=True, siblings=siblings
            )
        if report["status"] == "proven":
            if edit.kind in {"drop-call", "swap-calls"}:
                return {
                    "status": "survived",
                    "reason": "The verified contract permits this change to the call sequence.",
                }
            changed = next(f for f in functions if f.node.name == fn.node.name)
            helpers = {
                f.node.name: f.node for f in functions if f.node.name != fn.node.name
            }
            return difference(
                inline_scalar_calls(fn, helpers),
                inline_scalar_calls(changed, helpers),
                solver,
            )
        if report["status"] == "disproven":
            return {
                "status": "detected",
                "failure": report["function"],
                "obligation": report["obligation"],
                "inputs": report["inputs"],
            }
        if "failed_goal" in report or report.get("kind") == "wp_obligation":
            return {
                "status": "wp_rejected",
                "failure": report.get("function", fn.node.name),
                **(
                    {"failed_goal": report["failed_goal"]}
                    if "failed_goal" in report
                    else {}
                ),
                "obligation": report.get(
                    "kind", report.get("obligation", "certificate")
                ),
                "reason": report.get("reason", "WP proof rejected"),
            }
        return {
            "status": "inconclusive",
            "reason": report.get("reason", report["status"]),
            "diagnostics": report.get("diagnostics", []),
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
        result = {
            "baseline": report,
            "coverage_required": "whole-function",
            "incomplete_reasons": [],
        }
        if report["status"] != "proven":
            return {
                **result,
                "status": report["status"],
                "incomplete_reasons": ["baseline"],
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
            "incomplete_reasons": ["proof_control"],
        }
    solver = solver_module(mode)
    module = parse(source)
    definitions = {n.name: n for n in module.body if isinstance(n, ast.FunctionDef)}
    audited = []
    totals = Counter()
    incomplete: set[str] = set()
    for fn in functions:
        name = fn.node.name
        rows = []
        attempted = []
        truncated = False
        domain = fn.info.boundary.slots.get("result") if fn.info.boundary else None
        for edit in mutations(definitions[name], fn.info.boolean, domain, module):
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
        reasons = [
            reason
            for reason, active in (
                ("truncated", truncated),
                ("no_mutants", not rows),
                ("inconclusive", counts["inconclusive"] or counts["unsupported"]),
            )
            if active
        ]
        incomplete.update(reasons)
        if reasons:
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
                "incomplete_reasons": reasons,
                "counts": dict(counts),
                "mutations": rows,
            }
        )
        if counts["weak_spec"] and not fn.node.direct_wp:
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
        "incomplete_reasons": sorted(incomplete) if audited else ["no_mutants"],
        "functions": audited,
        "max_mutants_per_function": limit,
        "assumptions": [
            "Python source to IR translation",
            "AnTT kernel and native extensions",
            *report.get("assumptions", []),
        ],
        "scope": "Modeled return differences and surviving verified edits. Survivors may be equivalent. No application code executed.",
    }
