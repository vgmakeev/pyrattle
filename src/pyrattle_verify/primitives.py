"""Scalar primitives shared by the IR renderer and admission witnesses."""

import ast


class Minimum(ast.operator): ...


class Maximum(ast.operator): ...


class Absolute(ast.operator): ...


class TextLength(ast.operator): ...


class Prefix(ast.operator): ...


SCALARS = {
    "$prefix": Prefix,
    "min": Minimum,
    "max": Maximum,
    "abs": Absolute,
    "$strlen": TextLength,
}
RADIX = 1 << 63


def render(op, left, right) -> str | None:
    if op is Prefix:
        return f"({left} % {right})"
    if op is TextLength:
        # Every nonempty code is at least its length. The minimum covers "".
        return f"(min {left} ((({left} - of_nat 1) % of_nat {RADIX}) + of_nat 1))"
    if op is Absolute:
        return f"(abs {left})"
    if op is Minimum or op is Maximum:
        return f"({'min' if op is Minimum else 'max'} {left} {right})"
    return None


def evaluate(op, x, y):
    if op is Prefix:
        return x % y
    if op is TextLength:
        y = (x - 1) % RADIX + 1
    if op is Absolute:
        y = -x
    smaller = op in (Minimum, TextLength)
    if type(x) is int and type(y) is int:
        return min(x, y) if smaller else max(x, y)
    from importlib import import_module

    return import_module("z3").If(x <= y if smaller else x >= y, x, y)
