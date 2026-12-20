"""Certify short-circuit branches and a finite partition of Python list indices."""

import ast

from . import python_ir as ir
from .certificates import (
    Encoder,
    Fork,
    OutsideFragment,
    Tree,
    assertion,
    integer,
    operands,
)


def paths(test: ir.Decision):
    """Enumerate the tests actually evaluated on each exit, in goal order."""
    match test:
        case ir.Exists():
            raise OutsideFragment
        case bool(truth):
            yield truth, ()
        case ir.Compare():
            for truth in (True, False):
                yield truth, ((test, truth),)
        case ir.Negate(inner):
            for truth, path in paths(inner):
                yield not truth, path
        case ir.Junction(proceed, parts, _):
            pending = [()]
            for part in parts:
                continuing = []
                for prefix in pending:
                    for truth, suffix in paths(part):
                        if truth == proceed:
                            continuing.append(prefix + suffix)
                        else:
                            yield truth, prefix + suffix
                pending = continuing
            for path in pending:
                yield proceed, path


def decision_tree(
    rows: list[tuple[tuple[tuple[ir.Compare, bool], ...], Tree]], env
) -> Tree:
    """Recover the Boolean decision tree, preserving the direction of each test."""
    if len(rows) == 1 and not rows[0][0]:
        return rows[0][1]
    if not rows or not rows[0][0]:
        raise OutsideFragment
    test = rows[0][0][0][0]
    yes, no = [], []
    for path, tree in rows:
        if not path or path[0][0] != test:
            raise OutsideFragment
        (yes if path[0][1] else no).append((path[1:], tree))
    a, op, b = operands(test, env)
    kind = {ast.Lt: "ltb", ast.LtE: "leb", ast.Eq: "eqb", ast.NotEq: "eqb"}[op]
    if op is ast.NotEq:
        yes, no = no, yes
    return Fork(f"({kind} {a} {b})", decision_tree(yes, env), decision_tree(no, env))


def partition(index, lo, hi, trees) -> Tree:
    """A balanced tree of integer cuts. The leaf must prove index ≡ lo."""
    if hi == lo + 1:
        return next(trees)
    mid = (lo + hi) // 2
    return Fork(
        f"(ltb {index} {integer(mid, {})})",
        partition(index, lo, mid, trees),
        partition(index, mid, hi, trees),
    )


def expand(encoder: Encoder, step, rest, env, results, facts, checks) -> Tree | None:
    match step:
        case ir.Branch(test, yes, no) if not isinstance(test, ir.Compare):
            rows = []
            for truth, path in paths(test):
                tree = encoder.encode(
                    (yes if truth else no) + rest,
                    env.copy(),
                    results.copy(),
                    [*facts, *("(omega linear)" for _ in path)],
                    checks.copy(),
                )
                rows.append((path, tree))
            return decision_tree(rows, env)
        case ir.Store(owner, index, _) | ir.Pop(owner, index=index):
            pass
        case ir.Assign(_, ir.Index(owner, index, default=None)) | ir.Return(
            ir.Index(owner, index, default=None)
        ):
            pass
        case _:
            return None
    if index is None or isinstance(index, (int, str)):
        return None
    items = env[owner.name]
    if not isinstance(items, list) or len(items) > 128:
        raise OutsideFragment
    if not items and not isinstance(step, ir.Pop):
        raise OutsideFragment
    size = len(items)
    key = integer(index, env)
    bounds = [
        (assertion(c, env), encoder.cite(results, facts))
        for c in (ir.Compare(-size, ast.LtE, index), ir.Compare(index, ast.Lt, size))
    ]
    if not size:
        return encoder.leaf(
            integer(0, {}), results, facts, [*checks, *bounds], unreachable=True
        )
    trees = []
    for signed in range(-size, size):
        slot = signed + size if signed < 0 else signed
        branch = env.copy()
        premises = [*facts, "(omega linear)"]
        evidence = [*checks, *bounds]
        if isinstance(step, ir.Pop):
            updated = items[:slot] + items[slot + 1 :]
            branch = {k: updated if v is items else v for k, v in env.items()}
            if step.target is not None:
                branch[step.target] = items[slot]
        elif isinstance(step, ir.Store):
            updated = items.copy()
            updated[slot] = integer(step.value, env)
            branch = {k: updated if v is items else v for k, v in env.items()}
        elif isinstance(step, ir.Assign):
            branch[step.name] = items[slot]
        else:
            trees.append(encoder.leaf(items[slot], results, premises, evidence))
            continue
        trees.append(encoder.encode(rest, branch, results.copy(), premises, evidence))
    return partition(key, -size, size, iter(trees))
