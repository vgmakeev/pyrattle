"""Lossless fixed-width Unicode packing, including embedded NULs and surrogates."""

import ast
from typing import override

from ..primitives import RADIX, TextLength
from . import Model


class Text(Model):
    @override
    def encode(self, value, namespace):
        if type(value) is not str:
            raise TypeError("expected exact str")
        if not self.low <= len(value) <= self.high:
            raise ValueError("outside string length bounds")
        points = int.from_bytes(value.encode("utf-32-be", "surrogatepass"))
        return points * RADIX + len(value)

    @override
    def bounds(self):
        return ((ast.GtE, 0),)

    def lengths(self, key, line):
        from .. import python_ir as ir

        size = ir.Arithmetic(ir.Read(key, line), TextLength, 0)
        return tuple(
            ir.Compare(size, op, n)
            for op, n in super().bounds()
            if (op, n) not in {(ast.GtE, 0), (ast.LtE, RADIX - 1)}
        )


class Flag(Model):
    @override
    def encode(self, value, namespace):
        if type(value) is not bool:
            raise TypeError("expected exact bool")
        return int(value)


TEXT = Text("str", 0, RADIX - 1)
FLAG = Flag("bool", 0, 1)
