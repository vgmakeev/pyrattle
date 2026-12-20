"""Search for witnesses without ever treating a failed search as a proof."""

import ast
from importlib import import_module
from itertools import islice, product
from types import ModuleType
from typing import Any

from .frontend import Function, Goal
from .terms import Binary, Term


def solver_module(mode: str) -> ModuleType | None:
    if mode == "off":
        return None
    try:
        return import_module("z3")
    except ModuleNotFoundError as exc:
        if exc.name == "z3" and mode == "auto":
            return None
        raise


def _constants(term: Term):
    value = term.value
    if isinstance(value, int):
        yield value
    elif isinstance(value, Binary):
        # Term encodes a negative literal as 0 - n. Include its signed
        # neighbors so the first invalid negative index is a candidate.
        if (
            value.op is ast.Sub
            and value.left.value == 0
            and isinstance(value.right.value, int)
        ):
            yield -value.right.value
        yield from _constants(value.left)
        yield from _constants(value.right)


def _variables(term: Term):
    match term.value:
        case str(name):
            yield name
        case Binary(_, left, right):
            yield from _variables(left)
            yield from _variables(right)
        case int():
            return


def search(
    names: list[str], facts: list[Term], claim: Term | None, solver: ModuleType | None
):
    """Return a witness, UNSAT from Z3, or an inconclusive search."""
    if solver is not None:
        engine = solver.Solver()
        engine.set(timeout=5000)
        variables = {k: solver.Int(k) for k in names}
        engine.add(*(c.evaluate(variables) for c in facts))
        if claim is not None:
            engine.add(solver.Not(claim.evaluate(variables)))
        status = engine.check()
        if status == solver.unsat:
            return "unsat", None
        if status == solver.sat:
            model = engine.model()
            return "sat", {
                k: model.eval(v, model_completion=True).as_long()
                for k, v in variables.items()
            }
        return "unknown", None

    # Small examples for diagnostics and non-vacuity only. No user code runs.
    terms = facts if claim is None else [*facts, claim]
    constants = islice((n for t in terms for n in _constants(t)), 16)
    values = list(
        dict.fromkeys(
            [0, 1, -1, 2, -2, *(v for n in constants for v in (n, n + 1, n - 1, -n))]
        )
    )
    # Slots absent from this particular question can take any value. Do
    # not spend the search budget varying them before trying a new length.
    used = {name for t in terms for name in _variables(t)}
    active = [name for name in names if name in used]
    defaults = dict.fromkeys(names, 0)
    # Eliminate impossible individual field values before multiplying domains.
    # Otherwise even a few positive fields exhaust the budget varying the tail.
    domains = dict.fromkeys(active, values)
    if claim is None:
        for fact in facts:
            variables = set(_variables(fact))
            if len(variables) == 1:
                key = next(iter(variables))
                if key in domains:
                    domains[key] = [v for v in domains[key] if fact.evaluate({key: v})]
    for row in islice(product(*domains.values()), 4096):
        env = defaults | dict(zip(active, row, strict=True))
        if all(t.evaluate(env) for t in facts) and (
            claim is None or not claim.evaluate(env)
        ):
            return "sat", env
    return "unknown", None


def admission(fn: Function, solver: ModuleType | None):
    if fn.info.maps:
        from .functional import feasible

        return "sat" if feasible(fn.node) else "unknown"
    if fn.admission_cases:
        names = [f"x{i}" for i in range(len(fn.names) + 1)]
        statuses = []
        for case in fn.admission_cases:
            facts = fn.inputs + case
            status, env = search(names, facts, None, solver)
            if env is not None and all(c.evaluate(env) for c in facts):
                return "sat"
            statuses.append(status)
        return "unsat" if all(s == "unsat" for s in statuses) else "unknown"
    if not fn.inputs:
        return "sat"
    status, env = search(
        [f"x{i}" for i in range(len(fn.names))], fn.inputs, None, solver
    )
    if env is not None and not all(c.evaluate(env) for c in fn.inputs):
        return "unknown"
    return status


def violation(
    fn: Function, goal: Goal, solver: ModuleType | None
) -> dict[str, Any] | None:
    count = len(fn.names)
    names = [f"x{i}" for i in range(count)] + [f"x{count + i}" for i in goal.symbols]
    _, env = search(names, goal.facts, goal.claim, solver)
    if env is None:
        return None
    if not all(t.evaluate(env) for t in goal.facts) or goal.claim.evaluate(env):
        return {
            "status": "unknown",
            "reason": "The solver witness did not replay on the expression tree",
        }
    issue = {
        "status": "disproven",
        "function": fn.node.name,
        "line": goal.line,
        "obligation": goal.kind,
        "inputs": fn.info.witness(
            {key: env[f"x{i}"] for i, key in enumerate(fn.names)}
        ),
    }
    if goal.symbols:
        issue["status"] = "unknown"
        issue["reason"] = (
            "This abstract state satisfies the contracts or invariants. Reachability is unproven."
        )
        issue["abstract_state"] = [
            {"symbol": fn.symbols[i], "value": env[f"x{count + i}"]}
            for i in goal.symbols
        ]
    if goal.result is not None and not goal.result.symbols:
        value = goal.result.evaluate(env)
        issue["result"] = bool(value) if fn.info.boolean else value
    return issue
