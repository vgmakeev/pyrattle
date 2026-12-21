"""Second reading of typed return expressions, using only original Python AST and stdlib."""

import ast
from datetime import UTC, date, datetime, timedelta
from decimal import Decimal

from .source_expression import OutsideSource, SourceExpression, bounded

_DAY = 86400000000
_RADIX = 2**63


def number(n):
    if n < 0:
        return f"((of_nat 0) - (of_nat {-n}))"
    return f"(of_nat {n})"


def label(node):
    return node.id if isinstance(node, ast.Name) else ""


def unit(annotation, metadata=None):
    if isinstance(annotation, ast.Subscript):
        if label(annotation.value) == "Annotated" and isinstance(
            annotation.slice, ast.Tuple
        ):
            return unit(*annotation.slice.elts)
        if label(annotation.value) == "Literal":
            vals = (
                annotation.slice.elts
                if isinstance(annotation.slice, ast.Tuple)
                else [annotation.slice]
            )
            return tuple(ast.literal_eval(v) for v in vals)
    name = label(annotation)
    if not name:
        raise OutsideSource
    if name == "Decimal":
        if isinstance(metadata, ast.Call):
            metadata = next(
                (k.value for k in metadata.keywords if k.arg == "decimal_places"), None
            )
        if not isinstance(metadata, ast.Constant) or type(metadata.value) is not int:
            raise OutsideSource
        return 10**metadata.value
    return name


def read(tree, node) -> SourceExpression:
    classes = {c.name: c for c in tree.body if isinstance(c, ast.ClassDef)}
    enums = {
        k: [label(stmt.targets[0]) for stmt in c.body if isinstance(stmt, ast.Assign)]
        for k, c in classes.items()
        if any(label(b) in {"Enum", "StrEnum", "IntEnum"} for b in c.bases)
    }

    def fields(kind):
        if kind not in classes or kind in enums:
            return {}
        return {
            label(f.target): unit(f.annotation, f.value)
            for f in classes[kind].body
            if isinstance(f, ast.AnnAssign)
        }

    scope = {}
    for a in node.args.args:
        kind = unit(a.annotation)
        for name, t in (fields(kind) or {"": kind}).items():
            if fields(t):
                raise OutsideSource
            scope[a.arg + ("." + name if name else "")] = (f"x{len(scope)}", t)
    params = tuple(scope)
    result_type = unit(node.returns)
    output = fields(result_type)
    scales = {
        x
        for x in [result_type, *output.values(), *(t for _, t in scope.values())]
        if isinstance(x, int)
    }

    def value(x, hint=None):
        if isinstance(x, (ast.Name, ast.Attribute)) and ast.unparse(x) in scope:
            return scope[ast.unparse(x)]
        if isinstance(hint, tuple) and isinstance(x, ast.Constant):
            return number(hint.index(x.value)), hint
        match x:
            case ast.Constant(value=n) if type(n) is int:
                return number(n), "int"
            case ast.Constant(value=str() as t):
                code = 0
                for c in t:
                    code = (code << 32) + ord(c)
                return number(code * _RADIX + len(t)), "str"
            case ast.Constant(value=bytes() as b):
                return number(
                    sum(v << (8 * i) for i, v in enumerate(b)) * _RADIX + len(b)
                ), "bytes"
            case ast.Attribute(value=ast.Name(id=e), attr=k) if e in enums:
                return number(enums[e].index(k)), e
            case ast.Call(
                func=ast.Name(id="Decimal"), args=[ast.Constant(value=str() as s)]
            ) if len(scales) == 1:
                scale = next(iter(scales))
                n, d = Decimal(s).as_integer_ratio()
                return number(n * scale // d), scale
            case ast.Call(
                func=ast.Name(id="int"),
                args=[ast.BinOp(left=a, op=ast.Mult(), right=ast.Constant(value=k))],
            ):
                v, t = value(a)
                if t != k:
                    raise OutsideSource
                return v, "int"
            case ast.Call(func=ast.Name(id="len"), args=[arg]):
                v, t = value(arg)
                if t not in ("str", "bytes"):
                    raise OutsideSource
                return (
                    f"(min {v} ((({v} - of_nat 1) % of_nat {_RADIX}) + of_nat 1))",
                    "int",
                )
            case ast.Call(func=ast.Name(id="min" | "max" | "abs" as op), args=args):
                vs = [value(a) for a in args]
                return bounded(f"({op} {' '.join(v for v, _ in vs)})"), vs[0][1]
            case ast.Call(
                func=ast.Name(id="date" | "datetime" | "timedelta" as typ),
                args=args,
                keywords=kw,
            ):
                if (
                    typ == "timedelta"
                    and not args
                    and len(kw) == 1
                    and kw[0].arg == "days"
                    and not isinstance(kw[0].value, ast.Constant)
                ):
                    return value(kw[0].value)[0], "days"
                args = [ast.literal_eval(a) for a in args]
                keys = {
                    k.arg: ast.literal_eval(k.value) for k in kw if k.arg != "tzinfo"
                }
                if typ == "date":
                    return number(date(*args, **keys).toordinal()), typ
                delta = (
                    timedelta(*args, **keys)
                    if typ == "timedelta"
                    else datetime(*args, **keys, tzinfo=UTC)
                    - datetime(1970, 1, 1, tzinfo=UTC)
                )
                return number(delta // timedelta(microseconds=1)), typ
            case ast.UnaryOp(op=ast.USub(), operand=a):
                v, t = value(a)
                return f"((of_nat 0) - {v})", t
            case ast.BinOp(left=a, right=b, op=op):
                left, t = value(a)
                right, u = value(b)
                if t == "date" and u == "date":
                    return f"(({left} - {right}) * {number(_DAY)})", "timedelta"
                if u == "days" and t != "date":
                    right = f"((of_nat 0) + ({right} * {number(_DAY)}))"
                if t == "date" and u == "timedelta":
                    if not isinstance(b, ast.Call):
                        raise OutsideSource
                    right = number(
                        timedelta(
                            *[ast.literal_eval(v) for v in b.args],
                            **{k.arg: ast.literal_eval(k.value) for k in b.keywords},
                        ).days
                    )
                sign = {
                    ast.Add: "+",
                    ast.Sub: "-",
                    ast.Mult: "*",
                    ast.FloorDiv: "/",
                    ast.Mod: "%",
                }.get(type(op))
                if sign is None or isinstance(t, int) and sign in ("/", "%"):
                    raise OutsideSource
                return bounded(f"({left} {sign} {right})"), t
            case _:
                raise OutsideSource

    def choice(test, yes, no):
        match test:
            case ast.Compare(left=a, ops=[op], comparators=[b]):
                left, t = value(a)
                right, _ = value(b, t)
                if isinstance(op, (ast.Gt, ast.GtE)):
                    left, right = right, left
                if isinstance(op, ast.NotEq):
                    yes, no = no, yes
                sign = {
                    ast.Lt: "ltb",
                    ast.Gt: "ltb",
                    ast.LtE: "leb",
                    ast.GtE: "leb",
                    ast.Eq: "eqb",
                    ast.NotEq: "eqb",
                }.get(type(op))
                if sign is not None:
                    return bounded(f"(cond ({sign} {left} {right}) {yes} {no})")
            case ast.Call(
                func=ast.Attribute(value=a, attr="startswith"),
                args=[ast.Constant(value=bytes() as b)],
            ):
                low = value(test.args[0])[0]
                hi = number((int.from_bytes(b, "little") + 1) << 63)
                k = f"({value(a)[0]} % {number(2 ** (63 + 8 * len(b)))})"
                return f"(cond (leb {low} {k}) (cond (ltb {k} {hi}) {yes} {no}) {no})"
            case _:
                raise OutsideSource
        raise OutsideSource

    def result(expr):
        if result_type == "bool":
            return choice(expr, "true", "false")
        if not output:
            return value(expr, result_type)[0]
        if not isinstance(expr, ast.Call) or label(expr.func) != result_type:
            raise OutsideSource
        args = dict(zip(output, expr.args, strict=False))
        args.update({k.arg: k.value for k in expr.keywords})
        values = [value(args[k], t)[0] for k, t in output.items()]
        return bounded("(" + ", ".join(values) + ")")

    branches = []
    for stmt in node.body:
        match stmt:
            case ast.Assign(targets=[ast.Name(id=k)], value=v) if not branches:
                scope[k] = value(v)
            case ast.Assert():
                continue
            case ast.If(test=x, body=[ast.Return(value=v)], orelse=[]):
                branches.append((x, result(v)))
            case ast.Return(value=v) if stmt is node.body[-1]:
                term = result(v)
                for test, yes in reversed(branches):
                    term = choice(test, yes, term)
                return SourceExpression(params, term, tuple(output))
            case _:
                raise OutsideSource
    raise OutsideSource
