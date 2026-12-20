"""Exercise induction and collection expansion against CPython and AnTT."""

import ast
import runpy
from itertools import product
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove
from pyrattle_verify.frontend import lower

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/collections_total.py"
SOURCE = EXAMPLE.read_text()


def test_induction_and_collection_artifacts(tmp_path):
    path = tmp_path / "Lib.antt"
    report, functions = check_source(SOURCE, path, require_ir=True, z3_mode="off")
    assert report["ir_checked"] == ["add_pairs", "basket_total", "double_total"]
    proof = path.read_text()
    assert prove(proof, report["declarations"])["status"] == "proven"
    for marker, old, bad in [
        ("-- IR loop for add_pairs", "(v0 + (of_nat 1))", "(v0 + (of_nat 2))"),
        ("-- IR state for double_total", "x0 * (of_nat 2)", "x0 * (of_nat 3)"),
    ]:
        head, sep, tail = proof.partition(marker)
        assert sep and old in tail
        changed = head + sep + tail.replace(old, bad, 1)
        assert prove(changed, report["declarations"])["status"] == "unknown"
    api = runpy.run_path(str(EXAMPLE))
    for start, count in product((-(2**100), 0, 7), (0, 1, 16, 17, 1024)):
        assert api["add_pairs"](start, count) == start + 2 * count
    for fn, size in zip(functions[1:], (3, 2), strict=True):
        for cells in product((-1, 0, 2**100), repeat=size):
            items = list(cells)
            result = api[fn.node.name](items)
            assert items == list(cells)
            env = {f"x{i}": x for i, x in enumerate(cells)}
            assert all(g.claim.evaluate(env) for g in fn.goals)
            assert {g.result.evaluate(env) for g in fn.goals if g.result} == {result}


def test_corrupt_induction_is_not_a_concrete_witness():
    report, _ = check_source(
        SOURCE.replace("total += 2", "total += 3"), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "unknown"
    assert report["obligation"] == "invariant preservation"
    assert report["abstract_state"]


def test_comprehension_scope_and_slicing():
    source = """from pyrattle_verify import ensures
@ensures(lambda result, x: result == x + 5)
def f(x: int) -> int:
    i = x
    a = [i + 1 for i in range(5)[::-2]]
    return_value = a[0]
    return return_value + i
"""
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven"


@pytest.mark.parametrize(
    ("before", "after", "reason"),
    [
        ("@requires(lambda count: count >= 0)", "", "nonnegative"),
        ("return total", "return i", "independent"),
        ("total += 2", "i += 1", "read-only index"),
        ("total += 2", "break", "unsupported"),
        ("total += 2", "count -= 1", "unchanged"),
        ("for price in items]", "for price in items if price > 0]", "without filters"),
        (
            "for price in items]",
            "for price in items for other in items]",
            "one synchronous",
        ),
        ("total += price", "items.append(price)", "possible effects"),
        ("total += price", "items[0] = 1", "read-only list"),
        ("@requires(lambda items: len(items) == 2)", "", "fixed input list"),
    ],
)
def test_unsupported_iteration_shapes_fail_closed(before, after, reason):
    with pytest.raises(ValueError, match=reason):
        lower(ast.parse(SOURCE.replace(before, after, 1)))
