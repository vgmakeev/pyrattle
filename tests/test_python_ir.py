"""Compare paths with CPython only on fixtures authored in this suite."""

import ast
import runpy
from copy import deepcopy
from dataclasses import fields, is_dataclass
from itertools import product
from pathlib import Path

import pytest

from pyrattle_verify import ContractError, VerificationError
from pyrattle_verify.backend import check_source
from pyrattle_verify.frontend import lower, translate
from pyrattle_verify.symbolic import analyze

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
SLOTS = (EXAMPLES / "slots.py").read_text()
HEADER = """from pyrattle_verify import ensures, requires, invariant, decreases

@ensures(lambda result: result == result)
def f(x: int) -> int:
    """


def assert_no_ast(value):
    assert not isinstance(value, ast.AST)
    if is_dataclass(value) and not isinstance(value, type):
        for field in fields(value):
            assert_no_ast(getattr(value, field.name))
    elif isinstance(value, dict):
        for k, v in value.items():
            assert_no_ast(k)
            assert_no_ast(v)
    elif isinstance(value, (tuple, list, frozenset)):
        for item in value:
            assert_no_ast(item)


@pytest.mark.parametrize("name", ["payment", "slots", "transfer"])
def test_lowering_is_detached_and_repeatable(name):
    tree = ast.parse((EXAMPLES / f"{name}.py").read_text())
    before = ast.dump(tree, include_attributes=True)
    definitions = lower(tree)
    assert_no_ast(definitions)
    assert ast.dump(tree, include_attributes=True) == before
    tree.body.clear()
    first = analyze(definitions)
    again = analyze(definitions)
    assert first == again
    assert first[0].goals is not again[0].goals


def check_path(fn, expected, *args, claims=1):
    env = {f"x{i}": n for i, n in enumerate(args)}
    results = []
    for g in fn.goals:
        if all(f.evaluate(env) for f in g.facts):
            assert g.claim.evaluate(env)
            if g.result is not None:
                results.append(g.result.evaluate(env))
    assert results == [expected] * claims


def test_aliases_and_negative_indices_agree_with_cpython():
    api = runpy.run_path(str(EXAMPLES / "slots.py"))
    report, functions = check_source(SLOTS, z3_mode="off")
    assert report["status"] == "proven"
    for fn in functions:
        check = api[fn.node.name]
        for price in [-(2**130), -1, 0, 1, 99, 100, 101, 2**130]:
            if fn.node.name == "last_price":
                check_path(fn, check(price), price)
            else:
                for index in range(-2, 2):
                    check_path(fn, check(price, index), price, index)


def test_equal_allocations_rebinding_and_independent_indices(tmp_path):
    source = """from pyrattle_verify import ensures, requires

@requires(lambda i, j: -2 <= i < 2 and -2 <= j < 2)
@ensures(lambda result: result >= 0)
def update(i: int, j: int, amount: int) -> int:
    a = [1, 2]
    b = [1, 2]
    alias = a
    if amount < 0:
        alias = b
        amount *= -1
    alias[i] = amount
    left = a[j]
    right = b[-1]
    left += right
    return left + len(alias)
"""
    path = tmp_path / "fixture.py"
    path.write_text(source)
    api = runpy.run_path(str(path))
    (fn,) = translate(ast.parse(source))
    for i, j, n in product(range(-2, 2), range(-2, 2), [-5, 0, 7, 2**130]):
        check_path(fn, api["update"](i, j, n), i, j, n)


@pytest.mark.parametrize("action", ["return a[x]", "a[x] = 1\n    return x"])
@pytest.mark.parametrize(("guard", "bound"), [("x < 2", "lower"), ("x >= -2", "upper")])
def test_unproved_index_is_a_real_index_error(action, guard, bound, tmp_path):
    source = HEADER.replace("@ensures", f"@requires(lambda x: {guard})\n@ensures")
    source += "a = [0, 0]\n    " + action
    report, _ = check_source(source)
    assert report["status"] == "disproven"
    assert report["obligation"] == f"index {bound} bound"
    assert report["line"] == 7
    path = tmp_path / "fixture.py"
    path.write_text(source)
    api = runpy.run_path(str(path))
    with pytest.raises(IndexError):
        api["f"](**report["inputs"])


def test_empty_list_cannot_make_a_proof_vacuous():
    source = HEADER + "items = []\n    return items[x]"
    (fn,) = translate(ast.parse(source))
    assert [g.kind for g in fn.goals] == ["index lower bound", "index upper bound"]
    for x in range(-3, 4):
        assert not all(g.claim.evaluate({"x0": x}) for g in fn.goals)


def test_guarded_access_depends_on_current_length():
    source = (
        HEADER
        + """a = [0]
    if x > 0:
        a.append(10)
    if 0 <= x < len(a):
        return a[x]
    return 0"""
    )
    report, _ = check_source(source.replace("result == result", "result >= 0"))
    assert report["status"] == "proven"


def test_rebinding_instead_of_mutation_invalidates_the_contract(tmp_path):
    source = SLOTS.replace("alias = slots", "alias = [0, 0]")
    report, _ = check_source(source)
    assert report["status"] == "disproven"
    path = tmp_path / "fixture.py"
    path.write_text(source)
    api = runpy.run_path(str(path))
    with pytest.raises(ContractError):
        api["update_slot"](**report["inputs"])


@pytest.mark.parametrize(
    "body",
    [
        "x.append(1)\n    return x",
        "a = [x]\n    len = x\n    return len(a)",
        "a = [x]\n    return a",
        "a = [x]\n    a.append(a)\n    return x",
        "a = [x]\n    return a.pop(index=x)",
        "a = [x]\n    return a[0:1]",
        "a = [x]\n    return a[0] + x",
        "a = [x]\n    if False:\n        a.clear()\n    return x",
        "a = [x]\n    while x > 0:\n        invariant(x >= 0)\n        decreases(x)\n        a[0] = x\n        x -= 1\n    return x",
        "a = [x]\n    while x > 0:\n        invariant(x >= 0)\n        decreases(x)\n        x = a\n    return x",
    ],
)
def test_unmodeled_operations_are_rejected(body):
    with pytest.raises(ValueError):
        translate(ast.parse(HEADER + body))


def test_index_errors_and_returns_follow_cpython_across_aliases(tmp_path):
    """Exercise 36 programs, including writes that fail before the read."""
    path = tmp_path / "lists.py"
    references = ("a", "b", "alias")
    for initial, updated, source, target in product(
        ("a", "b"), ("a", "b"), references, references
    ):
        code = f"""from pyrattle_verify import ensures

@ensures(lambda result: result == result)
def f(i: int, j: int, n: int) -> int:
    a = [7, -9]
    b = [7, -9]
    alias = {initial}
    if -2 <= n < 2:
        alias.append(n)
        alias = {updated}
    {source}[i] = n
    value = {target}[j]
    return value + len(alias)
"""
        path.write_text(code)
        check = runpy.run_path(str(path))["f"]
        (fn,) = translate(ast.parse(code))
        for i, j, n in product(
            range(-4, 5), range(-4, 5), [-(2**130), -3, -2, 0, 1, 2, 2**130]
        ):
            env = {"x0": i, "x1": j, "x2": n}
            active = [g for g in fn.goals if all(t.evaluate(env) for t in g.facts)]
            returns = [g.result.evaluate(env) for g in active if g.result is not None]
            errors = [g for g in active if not g.claim.evaluate(env)]
            try:
                expected = check(i, j, n)
            except IndexError as exc:
                assert len(errors) == 1 and not returns
                tb = exc.__traceback__
                assert tb is not None
                while tb.tb_next is not None:
                    tb = tb.tb_next
                assert tb.tb_lineno == errors[0].line
            else:
                assert not errors and returns == [expected], (
                    code,
                    env,
                    returns,
                    expected,
                )


def test_pricing_paths_match_python():
    path = EXAMPLES / "pricing.py"
    api = runpy.run_path(str(path))
    report, functions = check_source(path.read_text(), require_ir=True, z3_mode="off")
    assert report["status"] == "proven"
    pair, discount = functions
    samples = [-(2**130), -1, 0, 1, 99, 100, 101, 2**130]
    for x in samples:
        check_path(pair, api["pair_price"](x), x)
        for expected in samples:
            check_path(
                discount, api["confirmed_discount"](x, expected), x, expected, claims=2
            )


MUTATIONS = {
    "stack": {"snapshot": ("return previous", "return value")},
    "cascade": {"cap": ("items[0] = 100", "items[0] = 101")},
    "conditional_state": {"cap": ("prices[0] = 100", "prices[0] = 101")},
    "pricing": {
        "multiplier": ("* 2", "* 3"),
        "fee": ("+= 1", "-= 1"),
        "bound": ("not 0 <=", "not -1 <="),
        "guard": ("or percent", "and percent"),
        "result": ("else percent", "else -1"),
    },
    "collections_total": {
        "sum": ("total += price", "total -= price"),
        "scale": ("price * 2", "price * 3"),
    },
    "batches": {
        "iterations": ("range(3)", "range(2)"),
        "increment": ("count += 1", "count += 2"),
        "direction": ("::-2", "::2"),
    },
    "shipping": {
        "default": ("return 3", "return 4"),
        "negative": ("return 5", "return -1"),
        "excess": ("return 0", "return 11"),
    },
}


def mutations():
    for stem, changes in MUTATIONS.items():
        source = (EXAMPLES / f"{stem}.py").read_text()
        for name, (before, after) in changes.items():
            if source.count(before) != 1:
                raise ValueError(f"stale mutation: {name}")
            yield stem, name, source.replace(before, after)


def test_contract_counterexamples_replay_in_python(tmp_path):
    import inspect

    for _, name, source in mutations():
        report, _ = check_source(source, require_ir=True, z3_mode="off")
        assert report["status"] == "disproven", name
        path = tmp_path / f"{name}.py"
        path.write_text(source)
        if "@verified\n" in source:
            # First check the import gate on the actual mutant. Exercise
            # its runtime contracts separately on the same input snapshot.
            with pytest.raises(VerificationError, match="disproven"):
                runpy.run_path(str(path))
            path = tmp_path / f"{name}_runtime.py"
            path.write_text(source.replace("@verified\n", ""))
        fn = runpy.run_path(str(path))[report["function"]]
        assert inspect.unwrap(fn)(**deepcopy(report["inputs"])) == report["result"]
        with pytest.raises(ContractError, match="postcondition"):
            fn(**deepcopy(report["inputs"]))


def test_return_if_only_reads_selected_element():
    source = HEADER + "items = [7]\n    return items[x] if x == 0 else 0"
    report, (fn,) = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven"
    for x in (-2, 0, 1, 2**130):
        check_path(fn, 7 if x == 0 else 0, x)


def test_match_first_success_and_default_agree_with_cpython():
    path = EXAMPLES / "shipping.py"
    api = runpy.run_path(str(path))
    report, (fee, days) = check_source(path.read_text(), require_ir=True, z3_mode="off")
    assert report["status"] == "proven"
    for zone, subtotal in product((-1, 0, 1, 2, 3, 2**130), (-1, 99, 100, 101, 2**130)):
        expected = api["delivery_fee"](zone, subtotal)
        check_path(fee, expected, zone, subtotal, claims=2)
    for n in (-(2**130), -1, 0, 3, 2**130):
        check_path(days, api["delivery_days"](n), 1, n)
        # The payload of a missing optional must never affect the result.
        check_path(days, api["delivery_days"](None), 0, n)


def test_non_exhaustive_match_falls_through_in_ir_but_ty_rejects_it():
    source = (
        HEADER
        + """match x:
        case -1:
            return 10
        case _ if x > 0:
            return 20
    return 30"""
    )
    report, _ = check_source(source, require_ir=True, z3_mode="off")
    assert report["stage"] == "ty"
    assert report["diagnostics"][0]["rule"] == "non-exhaustive-match"
    (fn,) = translate(ast.parse(source))
    for x, result in [(-1, 10), (0, 30), (1, 20), (-2, 30)]:
        check_path(fn, result, x)


@pytest.mark.parametrize(
    "pattern", ["True", "int()", "1 as value", "[first, *rest]", "name", "0.0"]
)
def test_unmodeled_match_patterns_are_rejected(pattern):
    source = (
        HEADER
        + f"match x:\n        case {pattern}:\n            return 1\n    return 0"
    )
    with pytest.raises(ValueError, match="unsupported"):
        lower(ast.parse(source))


@pytest.mark.parametrize("subject", ["x + 1", "x"])
def test_match_subject_must_be_stable(subject):
    source = (
        HEADER + f"x += 1\n    match {subject}:\n        case _:\n            return 1"
    )
    with pytest.raises(ValueError, match="match requires"):
        lower(ast.parse(source))


def test_batch_paths_match_cpython():
    path = EXAMPLES / "batches.py"
    api = runpy.run_path(str(path))
    report, (triple, available, spread) = check_source(
        path.read_text(), require_ir=True, z3_mode="off"
    )
    assert report["status"] == "proven"
    samples = [-(2**130), -1, 0, 1, 2**130]
    for x in samples:
        check_path(triple, api["triple"](x), x)
        for y in samples:
            check_path(available, api["available"](x, y), x, y, claims=2)
            check_path(spread, api["spread"](x, 42, y), x, 42, y)


@pytest.mark.parametrize(
    "sequence",
    [
        "range(0)",
        "range(4, -1, -2)",
        "range(10)[1:6:2]",
        "(x, x + 1, x + 2)",
        "[x, -x][::-1]",
    ],
)
def test_for_eager_inputs_and_loop_else(tmp_path, sequence):
    source = (
        HEADER
        + f"""total = 0
    for i in {sequence}:
        if i < 0:
            break
        if i == 0:
            continue
        total += i
        x += 1
    else:
        total += 5
    return total"""
    )
    path = tmp_path / "iteration.py"
    path.write_text(source)
    actual = runpy.run_path(str(path))["f"]
    report, (fn,) = check_source(source, require_ir=True, z3_mode="off")
    assert report["status"] == "proven"
    for x in (-2, -1, 0, 1, 2, 2**130):
        check_path(fn, actual(x), x)


@pytest.mark.parametrize(
    ("sequence", "reason"),
    [
        ("range(x)", "dynamic range needs"),
        ("range(0, 2, 0)", "zero range step"),
        ("range(17)", "16 iterations"),
        ("range(10**6)", "unsupported integer expression"),
        ("range(99999999999999999999999999999999999)", "16 iterations"),
        ("(x, 1)[::0]", "zero slice step"),
        ("[x, 1][x:]", "literal integer bound"),
        ("items", "for requires"),
    ],
)
def test_for_never_proves_a_truncated_prefix(sequence, reason):
    with pytest.raises(ValueError, match=reason):
        lower(ast.parse(HEADER + f"for i in {sequence}:\n        x += i\n    return x"))


def test_for_shadowed_range_and_large_control_expansion_rejected():
    loop = "for i in range(16):\n        if x == i:\n            continue\n        x += i\n    return x"
    with pytest.raises(ValueError, match="instruction budget"):
        lower(ast.parse(HEADER + loop))
    with pytest.raises(ValueError, match="unshadowed"):
        lower(ast.parse(HEADER + "range = x\n    " + loop))
    with pytest.raises(ValueError, match="unshadowed"):
        lower(ast.parse(HEADER.replace("def f(", "def range(") + loop))
