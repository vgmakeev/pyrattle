"""Mutable branches must retain every path, including the paths with no store."""

import ast
from pathlib import Path

import pytest

from pyrattle_verify.frontend import translate

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
PRICES = (EXAMPLES / "conditional_state.py").read_text()


def test_guard_over_a_mutable_input_does_not_become_an_entry_assumption():
    source = PRICES.replace(
        "lambda offer, result: not (offer > 100)",
        "lambda offer, prices, result: not (prices[0] > 100)",
    )
    with pytest.raises(ValueError, match="integer input guards"):
        translate(ast.parse(source))
