"""Infer postconditions from scalar paths or the converse of a decision rule."""

import ast
import subprocess
from collections.abc import Callable
from dataclasses import dataclass

from .backend import check_source
from .frontend import Function, comparison
from .terms import Binary, Term
from .witnesses import search

type ReturnPath = tuple[tuple[Term, ...], Term]


def expression(term: Term, names: dict[str, str]) -> ast.expr:
    match term.value:
        case int(n):
            return ast.Constant(value=n)
        case str(name):
            return ast.Name(id=names[name], ctx=ast.Load())
        case Binary(op, left, right):
            a, b = expression(left, names), expression(right, names)
            if issubclass(op, ast.cmpop):
                if isinstance(a, ast.Constant) and isinstance(b, ast.Name):
                    reverse = {ast.Lt: ast.Gt, ast.LtE: ast.GtE}
                    return ast.Compare(
                        left=b, ops=[reverse.get(op, op)()], comparators=[a]
                    )
                return ast.Compare(left=a, ops=[op()], comparators=[b])
            if isinstance(a, ast.Constant) and isinstance(b, ast.Constant):
                return ast.Constant(value=term.evaluate({}))
            return ast.BinOp(left=a, op=op(), right=b)


def decorator(names, guard, value):
    terms = [expression(t, names) for t in (*guard, value)]
    used = {n.id for term in terms for n in ast.walk(term) if isinstance(n, ast.Name)}
    args = ", ".join([*(n for n in names.values() if n in used), "result"])
    tests = " and ".join(ast.unparse(t) for t in terms[:-1])
    prefix = f"not ({tests}) or " if tests else ""
    return f"@ensures(lambda {args}: {prefix}result == {ast.unparse(terms[-1])})"


def simplify(names, paths, guard, value):
    # Search only ranks candidates. Even a successful simplification needs
    # a new strict proof with the proposed decorators in the original module.
    for fact in guard:
        shorter = [t for t in guard if t != fact]
        if not any(
            search(
                list(names), [*path, *shorter], comparison(ret, ast.Eq, value), None
            )[1]
            is not None
            for path, ret in paths
            if ret != value
        ):
            guard = shorter
    # Merge a weak bound and a disequality into a single strict bound.
    for term in guard.copy():
        match term.value:
            case Binary(op, a, b) if op is ast.LtE:
                for left, right in ((a, b), (b, a)):
                    different = comparison(left, ast.NotEq, right)
                    if different in guard:
                        guard.remove(different)
                        guard[guard.index(term)] = comparison(a, ast.Lt, b)
                        break
            case _:
                pass
    return guard


def candidates(fn: Function, paths: list[ReturnPath], weak, minimize: bool):
    names = {f"x{i}": name for i, name in enumerate(fn.names)}
    samples = {
        i: {x: row["inputs"][name] for x, name in names.items()}
        for i, row in weak.items()
    }
    choices = {}
    for path, value in paths:
        guard = list(dict.fromkeys(t for t in path if t not in fn.inputs))
        if len(guard) > 8 or sum(t.size for t in (*guard, value)) > 350:
            continue
        if not any(all(t.evaluate(env) for t in path) for env in samples.values()):
            continue
        if minimize:
            guard = simplify(names, paths, guard, value)
        rule = decorator(names, guard, value)
        if len(rule) > 350:
            continue
        choices[rule] = {
            i
            for i, env in samples.items()
            if all(t.evaluate(env) for t in guard)
            and value.evaluate(env) == weak[i]["original"]
        }
    remaining = set(weak)
    rules = []
    while remaining and choices and len(rules) < 8:
        best = min(choices, key=lambda r: (-len(choices[r] & remaining), len(r), r))
        if not remaining.intersection(choices[best]):
            break
        remaining -= choices.pop(best)
        rules.append(best)
    return rules


@dataclass(frozen=True)
class Proposal:
    line: int
    rules: list[str]
    replace_through: int | None = None

    def location(self):
        if self.replace_through is not None:
            return {"replace_lines": [self.line, self.replace_through]}
        return {"insert_before_line": self.line}

    def obligations(self):
        if self.replace_through is not None:
            return {f"ensures reverse at line {self.line}": 1}
        return {
            f"ensures at line {self.line + j}": j + 1 for j in range(len(self.rules))
        }


def converse(definition: ast.FunctionDef):
    for dec in definition.decorator_list:
        if not (
            isinstance(dec, ast.Call)
            and dec.end_lineno is not None
            and isinstance(dec.func, ast.Name)
            and dec.func.id == "ensures"
        ):
            continue
        pred = dec.args[0]
        if not isinstance(pred, ast.Lambda):
            continue
        match pred.body:
            case ast.BoolOp(
                op=ast.Or(),
                values=[
                    ast.UnaryOp(op=ast.Not(), operand=ast.Name(id="result") as result),
                    condition,
                ],
            ):
                body = ast.Compare(left=result, ops=[ast.Eq()], comparators=[condition])
                rule = (
                    "@ensures("
                    + ast.unparse(ast.Lambda(args=pred.args, body=body))
                    + ")"
                )
                return Proposal(dec.lineno, [rule], dec.end_lineno)
            case _:
                continue
    return None


def verify(source: str, proposal: Proposal, mode: str, siblings=()):
    lines = source.split("\n")
    start = proposal.line - 1
    lines[start : proposal.replace_through or start] = proposal.rules
    try:
        report, _ = check_source(
            "\n".join(lines), z3_mode=mode, require_ir=True, siblings=siblings
        )
        return report
    except (
        ValueError,
        SyntaxError,
        RecursionError,
        OSError,
        subprocess.TimeoutExpired,
    ):
        return {}


def suggest(
    source: str,
    definition: ast.FunctionDef,
    fn: Function,
    paths: list[ReturnPath],
    rows,
    edits: list[Callable[[str], str]],
    mode: str,
    siblings=(),
):
    weak = {i: row for i, row in enumerate(rows) if row["status"] == "weak_spec"}
    if fn.info.boolean:
        rule = converse(definition)
        proposals = [rule] if rule is not None else []
    elif (
        fn.info.validate_call
        or fn.info.validations
        or fn.info.annotated
        or any(kind != "int" for kind in fn.info.parameters.values())
        or fn.symbols
        or not 1 <= len(paths) <= 24
    ):
        return {
            "status": "skipped",
            "reason": "requires up to 24 concrete plain integer paths",
        }
    else:
        proposals = []
        for minimize in (True, False):
            rules = candidates(fn, paths, weak, minimize)
            proposal = Proposal(definition.lineno, rules)
            if rules and proposal not in proposals:
                proposals.append(proposal)
    for proposal in proposals:
        baseline = verify(source, proposal, mode, siblings)
        if baseline.get("status") != "proven":
            continue
        obligations = proposal.obligations()
        rejected = []
        for i in weak:
            report = verify(edits[i](source), proposal, mode, siblings)
            if (
                report.get("status") == "disproven"
                and report.get("function") == fn.node.name
                and report.get("obligation") in obligations
                and "inputs" in report
                and "result" in report
            ):
                rejected.append(
                    {
                        "mutation": i + 1,
                        "decorator": obligations[report["obligation"]],
                        "inputs": report["inputs"],
                        "result": report["result"],
                    }
                )
        if rejected:
            return {
                "status": "proven",
                "review_required": True,
                **proposal.location(),
                "decorators": proposal.rules,
                "rejected_mutations": rejected,
                "covered": len(rejected),
                "total": len(weak),
            }
    return {
        "status": "inconclusive",
        "reason": "no proven strengthening with a confirmed rejection",
    }
