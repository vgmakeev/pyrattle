"""Lower pure scalar expressions and short-circuit decisions."""

import ast

from . import python_ir as ir
from .primitives import SCALARS, Absolute, TextLength
from .schemas import reject


def read(node: ast.Name) -> ir.Read:
    return ir.Read(node.id, node.lineno)


def subscript(node: ast.expr) -> ir.Scalar | str:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    return scalar(node)


def scalar(node: ast.expr, *, division=False) -> ir.Scalar:
    match node:
        case ast.Subscript(value=ast.Name() as owner, slice=index):
            key = subscript(index)
            if not isinstance(key, (int, str)):
                reject(node, "contract subscripts require literal keys or indices")
            return ir.Item(read(owner), key)
        case ast.Name():
            return read(node)
        case ast.Constant(value=n) if type(n) is int:
            return n
        case ast.UnaryOp(op=ast.USub(), operand=arg):
            value = scalar(arg, division=division)
            return (
                -value if isinstance(value, int) else ir.Arithmetic(0, ast.Sub, value)
            )
        case ast.BinOp(left=x, op=op, right=y) if isinstance(
            op, (ast.Add, ast.Sub, ast.Mult)
        ) or (division and isinstance(op, (ast.FloorDiv, ast.Mod))):
            left, right = scalar(x, division=division), scalar(y, division=division)
            if (
                isinstance(op, ast.Mult)
                and not division
                and not isinstance(left, int)
                and not isinstance(right, int)
            ):
                reject(node, "multiplication requires one literal")
            return ir.Arithmetic(left, type(op), right)
        case ast.Call(func=ast.Name(id=key), args=args, keywords=[]) if key in SCALARS:
            op_type = SCALARS[key]
            if len(args) != (1 if op_type in (Absolute, TextLength) else 2):
                reject(node, "invalid scalar builtin arity")
            return ir.Arithmetic(
                scalar(args[0]), op_type, scalar(args[1]) if len(args) == 2 else 0
            )
        case ast.Call(func=ast.Name(id="sum"), args=[ast.Name() as owner], keywords=[]):
            return ir.Sum(read(owner))
        case ast.Call(func=ast.Name(id="len"), args=[ast.Name() as owner], keywords=[]):
            return ir.Length(read(owner))
        case _:
            reject(node, "unsupported integer expression")


def comparisons(node: ast.expr, *, division=False) -> tuple[ir.Compare, ...]:
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        return tuple(
            c for part in node.values for c in comparisons(part, division=division)
        )
    if not isinstance(node, ast.Compare):
        reject(node, "expected a comparison")
    match node:
        case ast.Compare(
            left=ast.Name() as owner,
            ops=[ast.Is() | ast.IsNot() as test],
            comparators=[ast.Constant(value=None)],
        ):
            return (
                ir.Compare(
                    ir.Presence(read(owner), None),
                    ast.Eq,
                    int(isinstance(test, ast.IsNot)),
                ),
            )
        case ast.Compare(
            left=ast.Constant(value=str() as key),
            ops=[ast.In() | ast.NotIn() as test],
            comparators=[ast.Name() as owner],
        ):
            return (
                ir.Compare(
                    ir.Presence(read(owner), key), ast.Eq, int(isinstance(test, ast.In))
                ),
            )
        case _:
            pass
    left = scalar(node.left, division=division)
    claims = []
    for op, other in zip(node.ops, node.comparators, strict=True):
        if not isinstance(op, (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
            reject(node, "unsupported comparison")
        right = scalar(other, division=division)
        claims.append(ir.Compare(left, type(op), right))
        left = right
    return tuple(claims)


def decision(node: ast.expr) -> ir.Decision:
    match node:
        case ast.Call(
            func=ast.Name(id="$route"), args=[ast.Constant(value=int() as tag)]
        ):
            return ir.Compare(tag, ast.Is, 0)
        case ast.Call(func=ast.Name(id="any")):
            from .quantifiers import universal

            return ir.Exists(universal(node, builtin="any"))
        case ast.Constant(value=v) if type(v) is bool:
            return v
        case ast.UnaryOp(op=ast.Not(), operand=operand):
            return ir.Negate(decision(operand))
        case ast.BoolOp(op=op, values=parts):
            return ir.Junction(
                isinstance(op, ast.And), tuple(map(decision, parts)), node.lineno
            )
        case _:
            parts = comparisons(node)
            return (
                parts[0] if len(parts) == 1 else ir.Junction(True, parts, node.lineno)
            )


def predicate(pred: ast.Lambda, *, boolean=False) -> ir.Predicate:
    names = frozenset(a.arg for a in pred.args.args)
    match pred.body:
        case ast.Compare(
            left=ast.Name(id="result"),
            ops=[ast.Eq()],
            comparators=[(ast.Compare() | ast.BoolOp()) as spec],
        ) if boolean and "result" in names:
            if any(
                isinstance(n, ast.Name) and n.id == "result" for n in ast.walk(spec)
            ):
                reject(spec, "the decision specification must be independent of result")
            return ir.Predicate(names, comparisons(spec), True, pred.lineno, exact=True)
        case ast.BoolOp(
            op=ast.Or(),
            values=[ast.UnaryOp(op=ast.Not(), operand=ast.Name(id="result")), then],
        ) if "result" in names:
            return ir.Predicate(names, comparisons(then), True, pred.lineno)
        case ast.BoolOp(
            op=ast.Or(), values=[ast.UnaryOp(op=ast.Not(), operand=guard), then]
        ):
            if any(
                isinstance(n, ast.Name) and n.id == "result" for n in ast.walk(guard)
            ):
                reject(guard, "conditional guard must only mention inputs")
            return ir.Predicate(
                names, comparisons(then), False, pred.lineno, when=comparisons(guard)
            )
        case ast.BoolOp(op=ast.Or(), values=[first, then]):
            guard = comparisons(first)
            if len(guard) != 1 or not isinstance(guard[0].left, ir.Presence):
                reject(first, "expected a None or dictionary membership guard")
            return ir.Predicate(names, comparisons(then), False, pred.lineno, guard[0])
        case _:
            return ir.Predicate(names, comparisons(pred.body), False, pred.lineno)
