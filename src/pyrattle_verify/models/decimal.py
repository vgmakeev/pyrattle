"""Exact decimal coefficients. Never round through float or ambient precision."""

import ast
from dataclasses import dataclass
from decimal import Context, Decimal, Inexact, InvalidOperation, localcontext
from typing import override

from ..schemas import reject
from . import Model

LIMIT = 10**18 - 1


def exact_context():
    ctx = Context(prec=60)
    ctx.traps[Inexact] = True
    return localcontext(ctx)


@dataclass(frozen=True)
class Fixed(Model):
    scale: int

    @property
    def factor(self):
        return 10**self.scale

    @override
    def encode(self, value, namespace) -> int:
        if type(value) is not Decimal or not value.is_finite():
            raise TypeError("expected finite Decimal")
        sign, digits, exp = value.as_tuple()
        if not isinstance(exp, int) or exp < -self.scale:
            raise ValueError("too many decimal places")
        if not any(digits):
            return 0
        if len(digits) + exp + self.scale > 18:
            raise ValueError("coefficient exceeds 18 digits")
        coefficient = int("".join(map(str, digits))) * 10 ** (self.scale + exp)
        return int(-coefficient if sign else coefficient)

    def literal(self, node: ast.expr) -> int:
        match node:
            case ast.Call(
                func=ast.Name(id="Decimal"),
                args=[ast.Constant(value=str() as text)],
                keywords=[],
            ):
                try:
                    return self.encode(Decimal(text), {})
                except (InvalidOperation, TypeError, ValueError) as exc:
                    reject(node, f"invalid Decimal literal ({exc})")
            case _:
                reject(node, "expected Decimal string literal")


def fixed(node: ast.expr):
    match node:
        case ast.Call(func=ast.Name(id="Field"), args=[], keywords=options):
            args = {arg.arg: arg.value for arg in options}
        case _:
            reject(node, "Decimal requires Field(decimal_places=...)")
    places = args.pop("decimal_places", None)
    if (
        not isinstance(places, ast.Constant)
        or type(places.value) is not int
        or not 0 <= places.value <= 18
    ):
        reject(node, "expected decimal_places between 0 and 18")
    model = Fixed("Decimal", -LIMIT, LIMIT, places.value)
    low, high = -LIMIT, LIMIT
    for op, expr in args.items():
        if op not in ("ge", "gt", "le", "lt"):
            reject(expr, "unsupported decimal constraint")
        if isinstance(expr, ast.Call):
            n = model.literal(expr)
        else:
            value = ast.literal_eval(expr)
            if type(value) is not int:
                reject(expr, "expected an integer or exact Decimal bound")
            n = value * model.factor
        if op in ("ge", "gt"):
            low = max(low, n + (op == "gt"))
        else:
            high = min(high, n - (op == "lt"))
    if low > high:
        reject(node, "empty Decimal domain")
    return Fixed(model.name, low, high, model.scale)
