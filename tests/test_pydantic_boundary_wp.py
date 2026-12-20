"""Closed validation boundaries, fresh model proofs and runtime references."""

import ast
import importlib.util
import runpy
from pathlib import Path

import pytest
from pydantic import ValidationError

from pyrattle_verify import ContractError, VerificationError
from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.frontend import lower

MODELS = Path(__file__).resolve().parents[1] / "examples/pydantic_models.py"
SOURCE = MODELS.read_text()
IMPORT = "from pyrattle_verify import ensures, verified\n"
HELPER = """@ensures(lambda result, n: result == n + 1)
def helper(n: int) -> int:
    return n + 1
"""
ENTRY = """@verified
@ensures(lambda n, result: result == n + 1)
def entry(n: int) -> int:
    return helper(n)
"""


def test_models_share_kernel_wp(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert (
        report["wp_checked"]
        == report["ir_checked"]
        == ["make_interval", "interval_width", "settle", "first_price"]
    )
    text = path.read_text()
    assert "(optional " in text and "(load " in text and "List ℤ" in text
    assert text.count("-- Checked model program") == 4 and report["obligations"] == 0
    assert prove(text, report["declarations"])["status"] == "proven"


@pytest.mark.parametrize(
    "old,new",
    [
        ("0 <= low <= high <= 100", "-1 <= low <= high <= 100"),
        ("0 <= low <= high <= 100", "0 <= low <= high <= 101"),
        ("0 <= low <= high <= 100", "0 <= low <= 100 and 0 <= high <= 100"),
        ("opening=order.balance", "opening=order.balance + 1"),
        ("remaining=order.balance - debit", "remaining=order.balance - debit - 1"),
        (
            SOURCE[
                SOURCE.index(
                    "    @model_validator", SOURCE.index("class TransferOrder")
                ) : SOURCE.index("class TransferReceipt")
            ],
            "",
        ),
        ("len(cart.items) == 0", "len(cart.items) < 0"),
        ("return price - cart.discount", "return cart.discount - price"),
    ],
)
def test_false_model_claim_fails_in_kernel(old, new, tmp_path):
    assert SOURCE.count(old) == 1
    path = tmp_path / "Bad.antt"
    report, _ = check_source(
        SOURCE.replace(old, new), path, require_ir=True, z3_mode="off"
    )
    assert (
        report["status"] == "unknown"
        and report["stage"] == "ir"
        and "failed_goal" in report
    ), report
    assert path.is_file()


@pytest.mark.parametrize(
    "stmt",
    [
        "global state",
        "nonlocal state",
        "import os",
        "from math import floor",
        'exec("pass")',
        'x = eval("3")',
        'x = __import__("os")',
        "alias = helper\n    return alias(n)",
    ],
)
def test_closed_body(stmt):
    source = (
        IMPORT
        + HELPER
        + ENTRY.replace("    return helper(n)", f"    {stmt}\n    return helper(n)")
    )
    with pytest.raises(ValueError):
        lower(ast.parse(source))


@pytest.mark.parametrize(
    "source",
    [
        "from pyrattle_verify import *\n" + HELPER,
        IMPORT + ENTRY.replace("n: int", "n, helper"),
        IMPORT + HELPER + ENTRY.replace("n: int", "n: int, helper: int"),
        SOURCE.replace("    def ordered", "    @property\n    def ordered"),
        SOURCE.replace("    def ordered", "    def __getattr__"),
        SOURCE.replace(
            "    low: int",
            "    @property\n    def hidden(self):\n        return 7\n    low: int",
        ),
        SOURCE.replace(
            "    low: int",
            "    def __getattr__(self,name):\n        return 0\n    low: int",
        ),
        SOURCE.replace('mode="after"', 'mode="before"', 1),
        SOURCE.replace(
            "        return self", "        print(self)\n        return self", 1
        ),
        SOURCE.replace(
            "return Range(low=low, high=high)",
            "return Range.model_construct(low=low, high=high)",
        ),
    ],
)
def test_closed_module(source):
    with pytest.raises(ValueError):
        lower(ast.parse(source))


def load_module(tmp_path, source):
    path = tmp_path / "sample.py"
    path.write_text(source)
    spec = importlib.util.spec_from_file_location("sample", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@pytest.mark.parametrize("nested", [True, False])
def test_rebinding_cannot_run_replacement(tmp_path, nested):
    extra = HELPER.replace("def helper", "def middle").replace(
        "return n + 1", "return helper(n)"
    )
    source = (
        IMPORT
        + HELPER
        + (extra + ENTRY.replace("helper(n)", "middle(n)") if nested else ENTRY)
    )
    mod = load_module(tmp_path, source)
    assert mod.entry(4) == 5
    original = mod.helper

    def evil(n):
        pytest.fail("replacement was called")

    mod.helper = evil
    with pytest.raises(VerificationError, match="helper"):
        mod.entry(4)
    mod.helper = original
    assert mod.entry(5) == 6


def test_guard_constructor_and_builtin(tmp_path):
    mod = load_module(tmp_path, SOURCE)
    cart = mod.Cart(items=[10], discount=4)
    mod.len = lambda _: 0
    with pytest.raises(VerificationError, match="len"):
        mod.first_price(cart)
    mod.Range = object
    with pytest.raises(VerificationError, match="Range"):
        mod.make_interval(5, 7)


def test_strict_runtime():
    api = runpy.run_path(str(MODELS))
    order = api["TransferOrder"]
    cart = api["Cart"]
    interval = api["make_interval"](0, 100)
    assert api["interval_width"](interval) == 100
    with pytest.raises(ContractError):
        api["make_interval"](7, 2)
    with pytest.raises(TypeError):
        api["make_interval"](False, 2)
    assert api["settle"](order(balance=9, amount=7, fee=2)).model_dump() == {
        "debited": 9,
        "opening": 9,
        "remaining": 0,
    }
    with pytest.raises(ValidationError):
        api["settle"](order.model_construct(balance=8, amount=7, fee=2))
    with pytest.raises(ValidationError):
        api["TransferReceipt"](debited=1, remaining=1, opening=1)
    for items, discount, price in [
        ([], None, 0),
        ([9], None, 9),
        ([-2], None, 0),
        ([6, 1], 2, 4),
        ([6], 12, 0),
    ]:
        assert api["first_price"](cart(items=items, discount=discount)) == price
    for items, discount in [(["7"], None), ([False], 0), ([1], "3"), ([1], True)]:
        with pytest.raises(ValidationError):
            api["first_price"](cart.model_construct(items=items, discount=discount))


def test_list_and_optional_fields_round_trip():
    source = (
        SOURCE[: SOURCE.index("@verified")]
        + """@verified
@ensures(lambda cart, result: len(result.items) == len(cart.items))
def copy_cart(cart: Cart) -> Cart:
    return Cart(discount=cart.discount, items=cart.items)
"""
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven" and report["wp_checked"] == ["copy_cart"], (
        report
    )


def test_model_index_return_needs_a_length_guard():
    source = (
        SOURCE[: SOURCE.index("@verified")]
        + """@verified
@requires(lambda cart: len(cart.items) > 0)
@ensures(lambda cart: len(cart.items) > 0)
def first(cart: Cart) -> int:
    return cart.items[0]
"""
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven" and report["wp_checked"] == ["first"], report
    bad, _ = check_source(
        source.replace("items[0]", "items[1]"), require_ir=True, z3_mode="off"
    )
    assert bad["status"] == "unknown" and "failed_goal" in bad, bad


def test_constructor_validation_needs_no_extra_ensures():
    source = SOURCE[: SOURCE.index("@verified\n@ensures(lambda result: 0")]
    source = source.replace("-> Self:", '-> "Range":', 1)
    source = source.replace(
        "@ensures(lambda result, low, high: result.low == low and result.high == high)\n",
        "",
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven" and report["wp_checked"] == ["make_interval"], (
        report
    )
    for expr in ("Range(low=-1, high=high)", "Range(low=high, high=low)"):
        bad, _ = check_source(
            source.replace("Range(low=low, high=high)", expr),
            require_ir=True,
            z3_mode="off",
        )
        assert bad["status"] == "unknown" and "failed_goal" in bad, bad
