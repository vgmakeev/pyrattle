"""Verify caller-visible state and replay counterexamples on CPython fixtures."""

import ast
import runpy
from pathlib import Path

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source
from pyrattle_verify.frontend import translate

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/state.py"
IMPORTS = "from pyrattle_verify import ensures, requires\n"


def load(tmp_path, source):
    path = tmp_path / "fixture.py"
    path.write_text(source)
    return runpy.run_path(str(path))["f"]


def test_verified_inputs_and_snapshots():
    api = runpy.run_path(str(EXAMPLE))
    balances = [50, 0]
    assert api["transfer"](balances, 9) == 9
    assert balances == [41, 9]
    with pytest.raises(ContractError):
        api["transfer"]([1], 9)
    counts = {"pending": 5}
    assert api["record_payment"](counts) == 1
    assert api["record_payment"](counts) == 2
    assert counts == {"pending": 5, "paid": 2}
    assert api["default_zero"](None) == 0
    assert api["default_zero"](-(2**120)) == -(2**120)
    xs = []
    for i in range(10):
        assert api["push"](xs, i) == i + 1
    assert xs == list(range(10))
    for fn, args in [
        ("transfer", ([True, 2], 1)),
        ("transfer", ((1, 2), 1)),
        ("default_zero", (True,)),
        ("record_payment", ({"x": False},)),
        ("record_payment", ({1: 2},)),
        ("push", ([[]], 0)),
    ]:
        with pytest.raises(TypeError):
            api[fn](*args)


def test_snapshots_follow_original_references_after_rebinding(tmp_path):
    source = (
        IMPORTS
        + """
@requires(lambda a: len(a) == 1)
@ensures(lambda a, old_a: a[0] == old_a[0] + 1)
@ensures(lambda d, old_d: "n" in old_d or len(d) == len(old_d) + 1)
@ensures(lambda d, a: d["n"] == a[0])
def f(a: list[int], d: dict[str, int]) -> int:
    alias = a
    a = [100]
    value = alias[0]
    alias[0] = value + 1
    other = d
    d = {"n": 0}
    other["n"] = value + 1
    return value
"""
    )
    report, _ = check_source(source)
    assert report["status"] == "proven", report
    xs, counts = [7], {"unrelated": 77}
    assert load(tmp_path, source)(xs, counts) == 7
    assert xs == [8] and counts == {"unrelated": 77, "n": 8}


@pytest.mark.parametrize(
    ("source", "error"),
    [
        (
            """@ensures(lambda result: result >= 0)
def f(data: dict[str, int]) -> int:
    return data["paid"]
""",
            KeyError,
        ),
        (
            """@ensures(lambda result: result >= 0)
def f(items: list[int]) -> int:
    return items[-1]
""",
            IndexError,
        ),
        (
            """@ensures(lambda result: result > 0)
def f(value: int | None) -> int:
    if value is None:
        return 0
    return 1
""",
            ContractError,
        ),
        (
            """@ensures(lambda old_counts, counts: len(counts) == len(old_counts) + 1)
def f(counts: dict[str, int]) -> int:
    counts["paid"] = 1
    return 1
""",
            ContractError,
        ),
        (
            """@requires(lambda d: "paid" in d)
@ensures(lambda result: result == 1)
def f(d: dict[str, int]) -> int:
    return len(d)
""",
            ContractError,
        ),
        (
            """@requires(lambda a: len(a) == 2)
@ensures(lambda a, old_a: a[0] == old_a[0] + 1)
def f(a: list[int]) -> int:
    a = [0, 0]
    a[0] = 1
    return 1
""",
            ContractError,
        ),
        (
            """@requires(lambda a: len(a) >= 4)
@ensures(lambda a, old_a: a[-1] == old_a[-1])
def f(a: list[int]) -> int:
    a[-1] = 7
    return 7
""",
            ContractError,
        ),
    ],
)
def test_replay_structured_counterexample(tmp_path, source, error):
    source = IMPORTS + source
    report, _ = check_source(source)
    assert report["status"] == "disproven", report
    with pytest.raises(error):
        load(tmp_path, source)(**report["inputs"])


def test_overlapping_list_ends_and_append_match_python(tmp_path):
    source = (
        IMPORTS
        + """
@requires(lambda a: len(a) >= 2)
@ensures(lambda a, old_a: len(a) == len(old_a) + 1)
@ensures(lambda result, a: result == a[1] + a[-2])
def f(a: list[int], x: int) -> int:
    a[1] = x
    a[-1] = x + 1
    a.append(10)
    left = a[1]
    right = a[-2]
    return left + right
"""
    )
    report, functions = check_source(source)
    assert report["status"] == "proven", report
    fn = functions[0]
    check = load(tmp_path, source)
    for n in [2, 3, 4, 5, 32, 10000]:
        xs = list(range(n))
        cols = {"x": -19, "a.size": n, "a.0": 0, "a.1": 1, "a.2": n - 2, "a.3": n - 1}
        env = {f"x{i}": cols[k] for i, k in enumerate(fn.names)}
        expected = check(xs, -19)
        matches = [g for g in fn.goals if all(f.evaluate(env) for f in g.facts)]
        assert all(g.claim.evaluate(env) for g in matches)
        assert {g.result.evaluate(env) for g in matches if g.result is not None} == {
            expected
        }


def test_guarded_optional_and_dict_access():
    source = """from typing import Optional
from pyrattle_verify import ensures, requires

@ensures(lambda result: result >= 0)
def f(x: Optional[int]) -> int:
    if x is not None and x >= 0:
        return x
    return 0

@requires(lambda data: "price" in data and data["price"] >= 0)
@ensures(lambda result: result >= 0)
def price(data: dict[str, int]) -> int:
    return data["price"]

@ensures(lambda result: result >= 0)
def discount(data: dict[str, int]) -> int:
    if "discount" not in data:
        return 0
    n = data["discount"]
    if n > 0:
        return n
    return 0
"""
    report, _ = check_source(source)
    assert report["status"] == "proven", report


def test_fixed_length_variable_index_and_local_dictionary():
    source = (
        IMPORTS
        + """
@requires(lambda items, i: len(items) == 2 and -2 <= i < 2)
@ensures(lambda result, x: result == x)
def f(items: list[int], i: int, x: int) -> int:
    cache = {"count": x}
    alias = cache
    alias["paid"] = x
    amount = cache["paid"]
    items[i] = amount
    return items[i]
"""
    )
    report, _ = check_source(source)
    assert report["status"] == "proven", report


@pytest.mark.parametrize(
    "source",
    [
        """@ensures(lambda result: result == 0)
def f(a: list[int], b: list[int]) -> int:
    return 0""",
        """@ensures(lambda result: result == 0)
def f(a: dict[str, int], b: dict[str, int]) -> int:
    return 0""",
        """@ensures(lambda result: result == 0)
def f(a: list[int], old_a: int) -> int:
    return 0""",
        """@ensures(lambda result: result == 0)
def f(a: list[int], i: int) -> int:
    return a[i]""",
        """@ensures(lambda result: result == 0)
def f(a: dict[str, int], key: int) -> int:
    return a[key]""",
        """@requires(lambda d: d["key"] > 0)
@ensures(lambda result: result > 0)
def f(d: dict[str, int]) -> int:
    return d["key"]""",
        """@ensures(lambda result: result == 0)
def f(a: list[int]) -> int:
    return g(a)

@ensures(lambda result: result == 0)
def g(a: list[int]) -> int:
    a.append(1)
    return 0""",
    ],
)
def test_reject_unsound_or_unmodeled_effects(source):
    with pytest.raises(ValueError):
        translate(ast.parse(IMPORTS + source))
