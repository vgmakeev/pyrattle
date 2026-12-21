"""Encode pure integer return values directly from Python syntax.

This module neither imports nor invokes the frontend, symbolic executor, or IR
encoder. The trusted fragment interprets Python ints as mathematical integers.
The resulting equality concerns the two encodings, not CPython execution.
"""

import ast
from copy import deepcopy
from dataclasses import dataclass
from itertools import islice


@dataclass(frozen=True)
class SourceExpression:
    parameters: tuple[str, ...]
    value: str
    fields: tuple[str, ...] = ()


class OutsideSource(Exception):
    pass


class TranslationError(ValueError):
    pass


def bounded(text: str) -> str:
    if len(text) > 65536:
        raise ValueError("source expression expansion too large")
    return text


def arithmetic(a, op, b) -> str:
    symbol = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(op))
    if symbol is None:
        raise OutsideSource
    return bounded(f"({a} {symbol} {b})")


def integer(node, scope: dict[str, str | list[str]]) -> str:
    match node:
        case ast.Constant(value=n) if type(n) is int:
            return f"(of_nat {n})"
        case ast.Name(id=name) if isinstance(value := scope.get(name), str):
            return value
        case ast.Call(
            func=ast.Name(id="len"), args=[ast.Name(id=name)], keywords=[]
        ) if isinstance(scope.get(name), list):
            return f"(of_nat {len(scope[name])})"
        case ast.Subscript(value=ast.Name(id=name), slice=index) if isinstance(
            scope.get(name), list
        ):
            return scope[name][literal(index)]
        case ast.UnaryOp(op=ast.USub(), operand=arg):
            return bounded(f"((of_nat 0) - {integer(arg, scope)})")
        case ast.BinOp(left=a, op=op, right=b):
            return arithmetic(integer(a, scope), op, integer(b, scope))
        case _:
            raise OutsideSource


def conditional(test, scope, yes, no):
    match test:
        case ast.UnaryOp(op=ast.Not(), operand=value):
            return conditional(value, scope, no, yes)
        case ast.BoolOp(op=ast.And(), values=parts):
            for part in reversed(parts):
                yes = conditional(part, scope, yes, no)
            return yes
        case ast.BoolOp(op=ast.Or(), values=parts):
            for part in reversed(parts):
                no = conditional(part, scope, yes, no)
            return no
        case ast.Compare(left=a, ops=ops, comparators=values) if len(ops) > 1:
            # The middle operands are pure integer expressions. Each comparison
            # routes its false result directly to the original fallback.
            for i in reversed(range(len(ops))):
                part = ast.Compare(
                    left=a if i == 0 else values[i - 1],
                    ops=[ops[i]],
                    comparators=[values[i]],
                )
                yes = conditional(part, scope, yes, no)
            return yes
        case ast.Compare(left=a, ops=[op], comparators=[b]):
            x, y = integer(a, scope), integer(b, scope)
            if isinstance(op, (ast.Gt, ast.GtE)):
                x, y = y, x
            if isinstance(op, (ast.Lt, ast.Gt)):
                compare = "ltb"
            elif isinstance(op, (ast.LtE, ast.GtE)):
                compare = "leb"
            elif isinstance(op, (ast.Eq, ast.NotEq)):
                compare = "eqb"
                if isinstance(op, ast.NotEq):
                    yes, no = no, yes
            else:
                raise OutsideSource
            return bounded(f"(cond ({compare} {x} {y}) {yes} {no})")
        case _:
            raise OutsideSource


def plain_function(node: ast.FunctionDef) -> bool:
    def plain(annotation):
        return isinstance(annotation, ast.Name) and annotation.id == "int"

    if not plain(node.returns) or not all(plain(p.annotation) for p in node.args.args):
        return False
    for deco in node.decorator_list:
        name = deco.func if isinstance(deco, ast.Call) else deco
        if not isinstance(name, ast.Name) or name.id not in {
            "verified",
            "ensures",
            "requires",
        }:
            return False
    return True


def literal(node) -> int:
    match node:
        case ast.Constant(value=n) if type(n) is int:
            return n
        case ast.UnaryOp(op=ast.USub(), operand=x):
            return -literal(x)
        case _:
            raise OutsideSource


def sequence(node, scope):
    """Materialize a small Python iterable once at loop entry."""
    selection = slice(None)
    if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Slice):
        spec = node.slice
        selection = slice(
            *(
                None if arg is None else literal(arg)
                for arg in (spec.lower, spec.upper, spec.step)
            )
        )
        if selection.step == 0:
            raise OutsideSource
        node = node.value
    match node:
        case ast.Tuple(elts=items) | ast.List(elts=items) if len(items) <= 16:
            return [integer(item, scope) for item in items][selection]
        case ast.Call(func=ast.Name(id="range"), args=args, keywords=[]) if (
            1 <= len(args) <= 3
        ):
            bounds = [literal(arg) for arg in args]
            if len(bounds) == 3 and not bounds[-1]:
                raise OutsideSource
            values = list(islice(range(*bounds)[selection], 17))
            if len(values) > 16:
                raise OutsideSource
            return [
                f"(of_nat {n})" if n >= 0 else f"((of_nat 0) - (of_nat {-n}))"
                for n in values
            ]
        case _:
            raise OutsideSource


def pattern(subject, case, scope, yes, no):
    match case:
        case ast.MatchAs(pattern=None, name=None):
            return yes
        case ast.MatchValue(value=value):
            return bounded(f"(cond (eqb {subject} {integer(value, scope)}) {yes} {no})")
        case ast.MatchOr(patterns=parts):
            for part in reversed(parts):
                no = pattern(subject, part, scope, yes, no)
            return no
        case _:
            raise OutsideSource


def expression(
    node: ast.FunctionDef, definitions: dict[str, ast.FunctionDef] | None = None
) -> SourceExpression | None:
    if not plain_function(node):
        return None
    active = {node.name}
    params = tuple(p.arg for p in node.args.args)
    remaining = 2048

    def result(value, scope):
        match value:
            case ast.Call(
                func=ast.Attribute(value=ast.Name(id=name), attr="pop"),
                args=args,
                keywords=[],
            ) if len(args) <= 1 and isinstance(scope.get(name), list):
                return scope[name].pop(literal(args[0]) if args else -1)
            case ast.Call(func=ast.Name(id="len")):
                return integer(value, scope)
            case _:
                pass
        if not isinstance(value, ast.Call):
            return integer(value, scope)
        if (
            value.keywords
            or not isinstance(value.func, ast.Name)
            or definitions is None
        ):
            raise OutsideSource
        name = value.func.id
        target = definitions.get(name)
        if (
            target is None
            or name in active
            or len(active) >= 64
            or not plain_function(target)
        ):
            raise OutsideSource
        formals = target.args.args
        if len(formals) != len(value.args):
            raise OutsideSource
        local = {
            p.arg: integer(arg, scope)
            for p, arg in zip(formals, value.args, strict=True)
        }
        active.add(name)
        try:
            return evaluate(target.body, local)
        finally:
            active.remove(name)

    def loop(stmt, rest, scope, advance, stop):
        values = sequence(stmt.iter, scope)

        def step(index, current):
            if index == len(values):
                return evaluate(stmt.orelse + rest, current, advance, stop)
            current[stmt.target.id] = values[index]
            return evaluate(
                stmt.body,
                current,
                lambda env: step(index + 1, env),
                lambda env: evaluate(rest, env, advance, stop),
            )

        return step(0, scope)

    def select(stmt, rest, scope, advance, stop):
        key = integer(stmt.subject, scope)

        def attempt(index):
            if index == len(stmt.cases):
                return evaluate(rest, deepcopy(scope), advance, stop)
            arm = stmt.cases[index]
            yes = evaluate(arm.body + rest, deepcopy(scope), advance, stop)
            if (
                isinstance(arm.pattern, ast.MatchAs)
                and arm.pattern.name is None
                and arm.pattern.pattern is None
                and arm.guard is None
            ):
                return yes
            no = attempt(index + 1)
            if arm.guard is not None:
                yes = conditional(arm.guard, scope, yes, no)
            return pattern(key, arm.pattern, scope, yes, no)

        return attempt(0)

    def evaluate(stmts, scope, advance=None, stop=None):
        nonlocal remaining
        for i, stmt in enumerate(stmts):
            remaining -= 1
            if remaining < 0:
                raise ValueError("too many source paths")
            match stmt:
                case ast.Assign(
                    targets=[ast.Name(id=name)], value=ast.List(elts=items)
                ):
                    scope[name] = [integer(item, scope) for item in items]
                case ast.Assign(
                    targets=[ast.Name(id=name)], value=ast.Name(id=owner)
                ) if isinstance(scope.get(owner), list):
                    scope[name] = scope[owner]
                case ast.Assign(
                    targets=[ast.Subscript(value=ast.Name(id=name), slice=index)],
                    value=value,
                ) if isinstance(scope.get(name), list):
                    scope[name][literal(index)] = integer(value, scope)
                case ast.Expr(
                    value=ast.Call(
                        func=ast.Attribute(value=ast.Name(id=name), attr="append"),
                        args=[item],
                        keywords=[],
                    )
                ) if isinstance(scope.get(name), list):
                    scope[name].append(integer(item, scope))
                case (
                    ast.Assign(targets=[ast.Name(id=name)], value=value)
                    | ast.AnnAssign(target=ast.Name(id=name), value=value)
                ):
                    scope[name] = result(value, scope)
                case ast.AugAssign(target=ast.Name(id=name), op=op, value=value) if (
                    name in scope
                ):
                    scope[name] = arithmetic(scope[name], op, integer(value, scope))
                case ast.If(test=test, body=yes, orelse=no):
                    rest = stmts[i + 1 :]
                    return conditional(
                        test,
                        scope,
                        evaluate(yes + rest, deepcopy(scope), advance, stop),
                        evaluate(no + rest, deepcopy(scope), advance, stop),
                    )
                case ast.For(target=ast.Name()):
                    return loop(stmt, stmts[i + 1 :], scope, advance, stop)
                case ast.Break() if stop is not None:
                    return stop(scope)
                case ast.Continue() if advance is not None:
                    return advance(scope)
                case ast.Match():
                    return select(stmt, stmts[i + 1 :], scope, advance, stop)
                case ast.Return(value=ast.IfExp(test=test, body=yes, orelse=no)):
                    return conditional(
                        test,
                        scope,
                        result(yes, deepcopy(scope)),
                        result(no, deepcopy(scope)),
                    )
                case ast.Return(value=value):
                    return result(value, scope)
                case _:
                    raise OutsideSource
        if advance is not None:
            return advance(scope)
        raise OutsideSource

    try:
        return SourceExpression(
            params,
            evaluate(node.body, {name: f"x{i}" for i, name in enumerate(params)}),
        )
    except (OutsideSource, IndexError):
        return None


def projected(tree, node) -> SourceExpression | None:
    """Read a flat typed signature and its return independently of model lowering."""
    from .source_models import read

    try:
        return read(tree, node)
    except (OutsideSource, ValueError, TypeError, KeyError, IndexError):
        return None
