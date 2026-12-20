"""Kernel and runtime controls for quantified lists and well-founded calls."""

import ast
import re
import runpy
from pathlib import Path

import pytest

from pyrattle_verify import ContractError, decreases, ensures
from pyrattle_verify.backend import check_source, prove

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def source_of(name):
    for stem in ("quantifiers", "recursion"):
        module = ast.parse((EXAMPLES / f"{stem}.py").read_text())
        for node in module.body:
            if isinstance(node, ast.FunctionDef) and node.name == name:
                return ast.unparse(module.body[0]) + "\n" + ast.unparse(node) + "\n"
    raise AssertionError(name)


@pytest.mark.parametrize("stem", ["quantifiers", "recursion"])
def test_kernel_replay(stem, tmp_path):
    dest = tmp_path / "Lib.antt"
    report, _ = check_source(
        (EXAMPLES / f"{stem}.py").read_text(), dest, require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven", report
    assert len(report["wp_checked"]) == 4
    assert report["wp_checked"] == report["ir_checked"]
    assert report["obligations"] == 0
    text = dest.read_text()
    assert text.count("data goal") == 1
    assert "(k : ℕ) → k <ₙ length" in text
    assert prove(text, report["declarations"])["status"] == "proven"
    if stem == "quantifiers":
        assert report["effects"]["increment_all"]["items"]["possible_changes"] == [
            "elements"
        ]
        assert "≤ₙ k → k <ₙ" in text
    else:
        assert text.count("-- Recursion on a natural budget") == 1
        fib = text.split("-- Recursive WP body for fib_nonneg")[1].split("-- Total WP")[
            0
        ]
        assert fib.count("(call ℤ (f ") == 2


@pytest.mark.parametrize(
    "name,before,after",
    [
        (
            "sum_nonnegative",
            "@requires(lambda items: all((x >= 0 for x in items)))",
            "",
        ),
        ("increment_all", "@requires(lambda items: all((x >= 0 for x in items)))", ""),
        ("increment_all", "items[j] > 0", "items[j] >= 0"),
        ("increment_all", "items[i] = value + 1", "items[i] = value"),
        ("max_element", "best >= items[j]", "best > items[j]"),
        ("max_element", "i < len(items)", "i <= len(items)"),
        ("count_positive", "value = items[i]", "value = items[i + 1]"),
        ("double_rec", "double_rec(n - 1)", "double_rec(n)"),
        ("double_rec", "double_rec(n - 1)", "double_rec(n + 1)"),
        ("double_rec", "decreases(n)", "decreases(n - 1)"),
        ("double_rec", "if n == 0:", "if n < 0:"),
        ("fib_nonneg", "fib_nonneg(n - 2)", "fib_nonneg(n)"),
        ("sum_prefix", "@requires(lambda items: all((x >= 0 for x in items)))", ""),
        ("sum_prefix", "items[n - 1]", "items[n]"),
    ],
)
def test_false_claims_reach_the_kernel(name, before, after, tmp_path):
    source = source_of(name)
    assert before in source, source
    path = tmp_path / "Lib.antt"
    report, _ = check_source(
        source.replace(before, after, 1), path, require_ir=True, z3_mode="off"
    )
    assert (
        report["status"] == "unknown"
        and report["stage"] == "ir"
        and "failed_goal" in report
    ), report
    assert path.exists()


@pytest.mark.parametrize(
    "before,after",
    [
        ("absurd (impossible refl)))", "refl))"),
        ("m y < m x → post y (f y)", "m y ≤ m x → post y (f y)"),
        ("lim dec (of_nat-suc n)", "lim lim (of_nat-suc n)"),
    ],
)
def test_bad_totality_rule(before, after, tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(
        source_of("double_rec"), path, require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven"
    text = path.read_text()
    bad = text.replace(before, after, 1)
    assert text != bad
    result = prove(bad, report["declarations"])
    assert result["status"] == "unknown" and "failed_goal" in result, result


def test_recursive_call_cannot_assume_another_post(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(
        source_of("double_rec"), path, require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven"
    text = path.read_text()
    bad, n = re.subn(
        r"\(goal\d+ \(x - \(of_nat 1\)\)\) \(λ v", r"(λ r. r ≡ (of_nat 0)) (λ v", text
    )
    assert n == 1
    result = prove(bad, report["declarations"])
    assert (
        result["status"] == "unknown"
        and result["failed_goal"] == report["declarations"] - 1
    ), result


def test_integer_parameter_as_bound():
    source = """from pyrattle_verify import requires, ensures
@requires(lambda items, low: all(x >= low for x in items))
@ensures(lambda items, low: all(x >= low for x in items))
def size(items:list[int],low:int)->int:
    return len(items)
"""
    result, _ = check_source(source, require_ir=True, z3_mode="off")
    assert result["status"] == "proven" and result["wp_checked"] == ["size"], result


def test_lists_runtime():
    api = runpy.run_path(str(EXAMPLES / "quantifiers.py"))
    for items in ([], [0], [2, 3, 0], list(range(2049))):
        assert api["sum_nonnegative"](items) == sum(items)
        assert api["count_positive"](items) == sum(x > 0 for x in items)
        before = items.copy()
        assert api["increment_all"](items) == len(before)
        assert items == [x + 1 for x in before]
    for items in ([-5], [-2, -3, -1], [5, 0, 5, 4]):
        assert api["max_element"](items) == max(items)
    with pytest.raises(ContractError):
        api["max_element"]([])
    for name in ("sum_nonnegative", "increment_all"):
        items = [1, -2, 4]
        with pytest.raises(ContractError):
            api[name](items)
        assert items == [1, -2, 4]


def test_recursive_runtime():
    api = runpy.run_path(str(EXAMPLES / "recursion.py"))
    assert api["countdown_add"](-8, 20) == 12
    assert api["double_rec"](0) == 0
    assert api["double_rec"](15) == 30
    assert api["fib_nonneg"](10) == 55
    assert api["sum_prefix"]([], 0) == 0
    assert api["sum_prefix"]([4, 10, 21], 2) == 14
    for xs, n in (([1, -1], 1), ([1], 2), ([], -1)):
        with pytest.raises(ContractError):
            api["sum_prefix"](xs, n)
    with pytest.raises(ContractError):
        api["double_rec"](-1)


def test_rank_runtime_rejects_non_descent_and_restores_context():
    @ensures(lambda result: result >= 0)
    def stuck(n: int) -> int:
        decreases(n)
        if n == 0:
            return 0
        return stuck(n)

    for n in (-1, 1, 2):
        with pytest.raises(ContractError):
            stuck(n)
        assert stuck(0) == 0


def test_inline_prefix_read_is_checked():
    source = (
        source_of("sum_prefix")
        .replace("    last = items[n - 1]\n", "")
        .replace("last + sum_prefix(", "items[n - 1] + sum_prefix(")
    )
    result, _ = check_source(source, require_ir=True, z3_mode="off")
    assert result["status"] == "proven" and result["wp_checked"] == ["sum_prefix"], (
        result
    )


def test_quantified_admission_requires_a_witness_only_for_nonempty_lists():
    source = """from pyrattle_verify import requires, ensures
@requires(lambda items: all(x > 0 for x in items))
@requires(lambda items: all(x < 0 for x in items))
@ensures(lambda result: result == 0)
def zero(items:list[int])->int:
    return 0
"""
    result, _ = check_source(source, require_ir=True, z3_mode="off")
    assert result["status"] == "proven", result
    constrained = source.replace(
        "@ensures", "@requires(lambda items: len(items)>0)\n@ensures"
    )
    result, _ = check_source(constrained, require_ir=True, z3_mode="off")
    assert result["status"] in {"unknown", "inconsistent"}, result


@pytest.mark.parametrize(
    "generator",
    [
        "x > 0 for x in items if x > 0",
        "x > 0 for x in items for y in items",
        "items[j] > 0 for j in range(0, len(items), 2)",
    ],
)
def test_unsupported_generators_fail_closed(generator):
    source = source_of("sum_nonnegative").replace("x >= 0 for x in items", generator, 1)
    with pytest.raises(ValueError, match="expected"):
        check_source(source, require_ir=True, z3_mode="off")


def test_runtime_all_postcondition():
    @ensures(lambda items: all(x > 0 for x in items))
    def bad(items: list[int]) -> int:
        items.append(0)
        return 0

    with pytest.raises(ContractError, match="postcondition"):
        bad([1])
