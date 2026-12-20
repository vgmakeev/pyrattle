"""Read a single, unfiltered generator without evaluating user code."""

import ast

from . import python_ir as ir
from .expressions import comparisons, scalar
from .schemas import reject


def universal(node, *, builtin="all"):
    match node:
        case ast.Call(
            func=ast.Name(id=operation),
            args=[
                ast.GeneratorExp(
                    elt=ast.Compare(left=a, ops=[op], comparators=[b]),
                    generators=[
                        ast.comprehension(
                            target=ast.Name(id=var), iter=domain, ifs=[], is_async=0
                        )
                    ],
                )
            ],
            keywords=[],
        ) if operation == builtin and isinstance(
            op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)
        ):
            pass
        case _:
            reject(
                node, "expected all(comparison for x in items) or a range of indices"
            )
    if var in {"len", "all", "range"}:
        reject(node, "generator shadows a builtin")
    lo = hi = None
    match domain:
        case ast.Name(id=owner):

            def element(e):
                return isinstance(e, ast.Name) and e.id == var
        case ast.Call(func=ast.Name(id="range"), args=args, keywords=[]) if len(
            args
        ) in (1, 2):
            lo = 0 if len(args) == 1 else scalar(args[0])
            hi = scalar(args[-1])

            def element(e):
                return (
                    isinstance(e, ast.Subscript)
                    and isinstance(e.value, ast.Name)
                    and isinstance(e.slice, ast.Name)
                    and e.slice.id == var
                )

            item = a if element(a) else b
            if not element(item):
                reject(node, "expected items[j] for j in range(...)")
            owner = item.value.id
            if owner == var:
                reject(node, "index shadows the list")
        case _:
            reject(node, "expected a list or range")
    if element(a) == element(b):
        reject(node, "expected one element and one integer bound")
    other = b if element(a) else a
    if any(
        isinstance(n, ast.Subscript) or isinstance(n, ast.Name) and n.id == var
        for n in ast.walk(other)
    ):
        reject(node, "expected an index-independent integer bound")
    x = ir.Read("$element", node.lineno)
    bound = scalar(other)
    claim = (
        ir.Compare(x, type(op), bound) if element(a) else ir.Compare(bound, type(op), x)
    )
    return ir.Universal(owner, claim, lo, hi)


def clauses(expr):
    if isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
        parts = [clauses(v) for v in expr.values]
        return tuple(c for cs, _ in parts for c in cs), tuple(
            q for _, qs in parts for q in qs
        )
    if isinstance(expr, ast.Call):
        return (), (universal(expr),)
    return comparisons(expr), ()


def quantified(expr):
    return any(isinstance(v, ast.GeneratorExp) for v in ast.walk(expr))


def validate_scope(pred):
    names = {a.arg for a in pred.args.args}
    if names & {"all", "len", "range"}:
        reject(pred, "quantifier builtin is shadowed")
    for node in ast.walk(pred.body):
        if isinstance(node, ast.GeneratorExp):
            gen = node.generators[0]
            targets = {n.id for n in ast.walk(gen.target) if isinstance(n, ast.Name)}
            for expr, bound in ((gen.iter, names), (node.elt, names | targets)):
                for n in ast.walk(expr):
                    if isinstance(n, ast.Name) and n.id not in bound | {"len", "range"}:
                        reject(n, "quantifier refers to an unbound variable")
