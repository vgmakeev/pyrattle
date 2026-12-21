"""Injective byte packing: low 63 bits for length, then little-endian octets."""

import ast
from typing import override

from ..primitives import RADIX
from .text import Text


class Binary(Text):
    @override
    def encode(self, value, namespace):
        if type(value) is not bytes:
            raise TypeError("expected exact bytes")
        if not self.low <= len(value) <= self.high:
            raise ValueError("outside byte length bounds")
        return int.from_bytes(value, "little") * RADIX + len(value)


BINARY = Binary("bytes", 0, RADIX - 1)


def prefix(value, header: bytes):
    # Modulo keeps precisely the first k octets and the length. The lower
    # endpoint excludes short inputs matching only after zero padding.
    low = BINARY.encode(header, {})
    high = low - len(header) + RADIX
    residue = ast.Call(
        ast.Name("$prefix", ast.Load()),
        [value, ast.Constant(RADIX << (8 * len(header)))],
        [],
    )
    return ast.Compare(
        ast.Constant(low), [ast.LtE(), ast.Lt()], [residue, ast.Constant(high)]
    )
