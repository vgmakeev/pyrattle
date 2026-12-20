"""One expression tree shared by AnTT, concrete evaluation and optional Z3."""

import ast
import operator
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from .primitives import SCALARS, evaluate, render


@dataclass(frozen=True)
class Term:
    value: "int | str | Binary"
    size: int = 5
    symbols: frozenset[int] = frozenset()

    @property
    def antt(self) -> str:
        match self.value:
            case int(n):
                return f"(of_nat {n})"
            case str(name):
                return name
            case Binary(op, left, right):
                if (
                    op in SCALARS.values()
                    and (special := render(op, left.antt, right.antt)) is not None
                ):
                    return special
                return f"({left.antt} {OPS[op][0]} {right.antt})"

    def evaluate(self, env: Mapping[str, Any]) -> Any:
        match self.value:
            case int(n):
                return n
            case str(name):
                return env[name]
            case Binary(op, left, right):
                if op in SCALARS.values():
                    return evaluate(op, left.evaluate(env), right.evaluate(env))
                return OPS[op][1](left.evaluate(env), right.evaluate(env))


@dataclass(frozen=True)
class Binary:
    op: type[ast.operator] | type[ast.cmpop]
    left: Term
    right: Term

    @property
    def size(self) -> int:
        return self.left.size + self.right.size + 5


OPS: dict[type[ast.operator] | type[ast.cmpop], tuple[str, Any]] = {
    ast.Add: ("+", operator.add),
    ast.Sub: ("-", operator.sub),
    ast.Mult: ("*", operator.mul),
    ast.Lt: ("<", operator.lt),
    ast.LtE: ("≤", operator.le),
    ast.Eq: ("≡", operator.eq),
    ast.NotEq: ("≢", operator.ne),
}
