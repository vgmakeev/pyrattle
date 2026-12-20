"""Rattle's comparison claims must describe the actual Python path."""

import ast
import operator
from itertools import product

import pytest

from pyrattle_verify.frontend import branches
from pyrattle_verify.terms import Term


@pytest.mark.parametrize(
    "symbol,op",
    [
        ("==", operator.eq),
        ("!=", operator.ne),
        ("<", operator.lt),
        (">", operator.gt),
        ("<=", operator.le),
        (">=", operator.ge),
    ],
)
def test_claims_partition_python_inputs(symbol, op):
    node = ast.parse(f"x {symbol} y", mode="eval").body
    paths = list(branches(node, {"x": Term("x"), "y": Term("y")}, None))
    assert len(paths) == 2
    for x, y in product((-(1 << 130), -1, 0, 1, 1 << 130), repeat=2):
        assert [
            truth
            for truth, facts in paths
            if all(f.evaluate({"x": x, "y": y}) for f in facts)
        ] == [op(x, y)]
