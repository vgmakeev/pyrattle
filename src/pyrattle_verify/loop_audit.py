"""Cross-check ordinary while functions without invoking the AST lowerer.

Both representations are read as ordered structural signatures. Unsupported
source forms opt out. For covered source any unexpected IR shape fails closed.
This is a translation consistency check, not a proof of CPython semantics.
"""

import ast

from . import python_ir as ir


class OutsideAudit(Exception):
    pass


def expr(node, *, direct=False):
    match node:
        case ast.Name(id=name) | ir.Read(name):
            return ("name", name)
        case ast.Constant(value=n) | (int() as n) if type(n) is int:
            return n
        case ast.UnaryOp(op=ast.USub(), operand=x):
            value = expr(x)
            return -value if type(value) is int else (ast.Sub, 0, value)
        case ast.BinOp(left=a, op=op, right=b):
            return (type(op), expr(a), expr(b))
        case ir.Arithmetic(a, op, b):
            return (op, expr(a), expr(b))
        case ast.Call(func=ast.Name(id="len"), args=[owner], keywords=[]) | ir.Length(
            owner
        ):
            return ("len", expr(owner))
        case ast.Subscript(value=owner, slice=index):
            return ("index" if direct else "item", expr(owner), expr(index))
        case ir.Index(owner, index, _, None) if direct:
            return ("index", expr(owner), expr(index))
        case ir.Item(owner, index) if not direct:
            return ("item", expr(owner), expr(index))
        case ast.List(elts=items) | ir.Allocate(items):
            return ("list", tuple(map(expr, items)))
        case _:
            raise OutsideAudit


def comparisons(node):
    if isinstance(node, ast.Compare):
        values = [expr(node.left), *map(expr, node.comparators)]
        return tuple(
            (type(op), values[i], values[i + 1]) for i, op in enumerate(node.ops)
        )
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        return tuple(c for part in node.values for c in comparisons(part))
    raise OutsideAudit


def decision(node):
    match node:
        case ast.Compare():
            parts = comparisons(node)
            return parts[0] if len(parts) == 1 else ("and", parts)
        case ir.Compare(a, op, b):
            return (op, expr(a), expr(b))
        case ast.UnaryOp(op=ast.Not(), operand=x) | ir.Negate(x):
            return ("not", decision(x))
        case ast.BoolOp(op=op, values=parts):
            return (
                "and" if isinstance(op, ast.And) else "or",
                tuple(map(decision, parts)),
            )
        case ir.Junction(conjunction, parts):
            return ("and" if conjunction else "or", tuple(map(decision, parts)))
        case ast.Constant(value=v) if type(v) is bool:
            return v
        case bool():
            return node
        case _:
            raise OutsideAudit


def marker(stmt, name):
    match stmt:
        case ast.Expr(
            value=ast.Call(func=ast.Name(id=key), args=[arg], keywords=[])
        ) if key == name:
            return arg
        case _:
            raise OutsideAudit


def statement(stmt):
    match stmt:
        case ast.Expr(
            value=ast.Call(
                func=ast.Attribute(value=owner, attr="append"),
                args=[value],
                keywords=[],
            )
        ) | ir.Store(owner, None, value):
            return ("append", expr(owner), expr(value))
        case ast.Expr(
            value=ast.Call(
                func=ast.Attribute(value=owner, attr="pop"), args=[], keywords=[]
            )
        ) | ir.Pop(owner, None, _, -1):
            return ("pop", expr(owner))
        case (
            ast.Assign(
                targets=[ast.Name(id=dest)],
                value=ast.Call(
                    func=ast.Attribute(value=owner, attr="pop"), args=[], keywords=[]
                ),
            )
            | ast.AnnAssign(
                target=ast.Name(id=dest),
                value=ast.Call(
                    func=ast.Attribute(value=owner, attr="pop"), args=[], keywords=[]
                ),
            )
            | ir.Pop(owner, dest, _, -1)
        ):
            return ("pop", expr(owner), dest)
        case ast.While(test=test, body=[first, second, *body], orelse=[]):
            inv = marker(first, "invariant")
            rank = marker(second, "decreases")
            writes = {
                n.id
                for n in ast.walk(stmt)
                if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
            }
            return (
                "while",
                stmt.lineno,
                decision(test),
                comparisons(inv),
                expr(rank),
                tuple(sorted(writes)),
                inv.lineno,
                rank.lineno,
                block(body),
            )
        case ir.Loop(test, inv, rank, body, writes, line, inv_line, rank_line):
            return (
                "while",
                line,
                decision(test),
                tuple(map(decision, inv)),
                expr(rank),
                writes,
                inv_line,
                rank_line,
                block(body),
            )
        case ast.If(test=test, body=yes, orelse=no) | ir.Branch(test, yes, no):
            return ("if", decision(test), block(yes), block(no))
        case (
            ast.Assign(targets=[ast.Name(id=name)], value=value)
            | ast.AnnAssign(target=ast.Name(id=name), value=value)
            | ir.Assign(name, value)
        ):
            return ("assign", name, expr(value, direct=True))
        case ir.Store(owner, index, value, _, op) if op is not None:
            address = ("item", expr(owner), expr(index))
            return ("store", expr(owner), expr(index), (op, address, expr(value)))
        case ast.AugAssign(
            target=ast.Subscript(value=owner, slice=index) as target, op=op, value=value
        ):
            return (
                "store",
                expr(owner),
                expr(index),
                (type(op), expr(target), expr(value)),
            )
        case ast.AugAssign(target=ast.Name(id=name), op=op, value=value):
            return ("assign", name, (type(op), ("name", name), expr(value)))
        case ast.Assign(
            targets=[ast.Subscript(value=owner, slice=index)], value=value
        ) | ir.Store(owner, index, value):
            return ("store", expr(owner), expr(index), expr(value))
        case ast.Return(value=value) | ir.Return(value):
            return ("return", expr(value, direct=True))
        case ast.Assert(test=test):
            return ("assert", comparisons(test))
        case ir.Assert(claims):
            return ("assert", tuple(map(decision, claims)))
        case _:
            raise OutsideAudit


def block(body):
    return tuple(map(statement, body))


def audit_loops(node: ast.FunctionDef, fn: ir.Definition) -> bool | None:
    """Compare whole blocks so moving an alias or a loop is observable."""
    if not any(isinstance(n, ast.While) for n in ast.walk(node)):
        return
    try:
        expected = block(node.body)
    except OutsideAudit:
        return False
    try:
        if expected == block(fn.body):
            return True
    except OutsideAudit:
        pass
    raise ValueError(
        f"line {node.lineno}: while translation differs from Python source in {node.name}"
    )
