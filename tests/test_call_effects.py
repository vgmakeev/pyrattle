"""Caller reasoning must use proven contracts and preserve caller-visible aliases."""

import ast
import runpy
from itertools import product
from pathlib import Path

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source
from pyrattle_verify.frontend import translate

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"
HEADER = "from pyrattle_verify import ensures, requires\n"


def proven(text):
    result, _ = check_source(text)
    assert result["status"] == "proven", result
    return result


def fixture(tmp_path, text):
    path = tmp_path / "case.py"
    path.write_text(text)
    return runpy.run_path(str(path))


def test_three_deep_calls_frame_and_multiple_snapshots():
    example = EXAMPLES / "effects.py"
    report = proven(example.read_text())
    assert report["effects"]["book_twice"] == {
        "accounts": {"may_change_indices": [0], "possible_append_counts": [0]},
        "log": {"may_write_keys": ["last_credit"]},
    }
    api = runpy.run_path(str(example))
    balances, log = [100, 10], {"pending": 4}
    assert api["book_twice"](balances, log, 7) == 114
    assert balances == [114, 10] and log == {"pending": 4, "last_credit": 7}
    with pytest.raises(ContractError):
        api["book_twice"](balances, log, -1)
    assert balances == [114, 10]


def test_alias_rebinding_and_sibling_paths(tmp_path):
    source = (
        HEADER
        + """
@requires(lambda a: len(a) == 2)
@ensures(lambda a, old_a, x: a[0] == old_a[0] + x)
@ensures(lambda a, old_a: a[1] == old_a[1])
def apply(a: list[int], x: int) -> int:
    alias = a
    a = [14, 15]
    first = alias[0]
    if x > 0:
        increase(alias, x)
        return alias[0]
    alias[0] = first + x
    return alias[0]

@requires(lambda x: x > 0)
@requires(lambda v: len(v) == 2)
@ensures(lambda v, old_v, x: v[0] == old_v[0] + x)
def increase(v: list[int], x: int) -> int:
    n = v[0]
    v[0] = n + x
    return 0
"""
    )
    proven(source)
    api = fixture(tmp_path, source)
    for x in (-4, 0, 7):
        xs = [2, 9]
        assert api["apply"](xs, x) == 2 + x
        assert xs == [2 + x, 9]


def test_weak_effect_contract_never_reuses_previous_value_or_implementation():
    source = (
        HEADER
        + """
@requires(lambda a: len(a) == 1)
@ensures(lambda a: a[0] >= 0)
def reset(a: list[int]) -> int:
    a[0] = 0
    return 0

@ensures(lambda result: result == 0)
def f(x: int) -> int:
    a = [0]
    reset(a)
    return a[0]
"""
    )
    result, _ = check_source(source)
    assert result["status"] == "unknown", result
    assert result["function"] == "f"
    assert any("reset a[0]" in row["symbol"] for row in result["abstract_state"])
    proven(source.replace("a[0] >= 0", "a[0] == 0"))


@pytest.mark.parametrize("given", ["[]", "[0]", "[3, 4, 5]"])
def test_wrong_length_rejected_before_any_postcondition(tmp_path, given):
    source = (
        HEADER
        + f"""
@requires(lambda a: len(a) == 2)
@ensures(lambda a: a[1] == 1)
def set_second(a: list[int]) -> int:
    a[1] = 1
    return 1

@ensures(lambda result: result == 1)
def f(x: int) -> int:
    items = {given}
    return set_second(items)
"""
    )
    result, _ = check_source(source)
    assert result["status"] == "disproven", result
    assert result["obligation"] == "requires set_second"
    with pytest.raises(ContractError):
        fixture(tmp_path, source)["f"](**result["inputs"])


def test_transitive_literal_key_reaches_original_dict_and_witness(tmp_path):
    source = (
        HEADER
        + """
@requires(lambda data: "paid" in data and data["paid"] > 0)
@ensures(lambda data, old_data: data["paid"] == old_data["paid"] + 1)
def add(data: dict[str, int]) -> int:
    n = data["paid"]
    data["paid"] = n + 1
    return 0

@ensures(lambda result: result == 1)
def caller(d: dict[str, int]) -> int:
    add(d)
    return 1
"""
    )
    report, _ = check_source(source)
    assert report["status"] == "disproven", report
    assert report["obligation"] == "requires add"
    with pytest.raises(ContractError):
        fixture(tmp_path, source)["caller"](**report["inputs"])


def test_guarded_dictionary_postconditions_and_unmodified_keys(tmp_path):
    before = (EXAMPLES / "state.py").read_text()
    callee = before[
        before.index("@ensures(lambda counts") : before.index(
            "@verified\n@ensures(lambda value"
        )
    ]
    source = (
        HEADER
        + callee
        + """
@requires(lambda d: "other" in d)
@ensures(lambda d, old_d: d["other"] == old_d["other"])
@ensures(lambda d, result: d["paid"] == result)
@ensures(lambda old_d, result: "paid" in old_d or result == 1)
@ensures(lambda old_d, result: "paid" not in old_d or result == old_d["paid"] + 1)
def f(d: dict[str, int]) -> int:
    alias = d
    return record_payment(alias)
"""
    )
    proven(source)
    api = fixture(tmp_path, source)
    counts = {"other": 2, "extra": 83}
    assert api["f"](counts) == 1
    assert api["f"](counts) == 2
    assert counts == {"paid": 2, "other": 2, "extra": 83}


def test_variable_list_suffix_and_append_compose(tmp_path):
    source = (
        HEADER
        + """
@requires(lambda xs: len(xs) > 0)
@ensures(lambda xs, x: xs[-2] == x and xs[-1] == x + 1)
def change(xs: list[int], x: int) -> int:
    xs[-1] = x
    xs.append(x + 1)
    return x

@requires(lambda a: len(a) >= 2)
@ensures(lambda a, old_a: a[0] == old_a[0] and len(a) == len(old_a) + 1)
@ensures(lambda a, x: a[-2] == x and a[-1] == x + 1)
def caller(a: list[int], x: int) -> int:
    change(a, x)
    return len(a)
"""
    )
    proven(source)
    api = fixture(tmp_path, source)
    for n in [2, 3, 10, 1024]:
        a = list(range(n))
        assert api["caller"](a, 12) == n + 1
        assert a == [*range(n - 1), 12, 13]


def test_optional_defaults_cross_call_boundary():
    source = (
        HEADER
        + """
@ensures(lambda value, result: value is None or result == value)
@ensures(lambda value, result: value is not None or result == 0)
def default_zero(value: int | None) -> int:
    if value is None:
        return 0
    return value

@ensures(lambda x, result: result == x)
def f(x: int) -> int:
    first = default_zero(None)
    second = default_zero(x)
    return first + second
"""
    )
    proven(source)


def test_conditional_write_is_not_guaranteed_on_every_return():
    source = (
        HEADER
        + """
@ensures(lambda a, old_a: len(a) >= len(old_a))
def maybe_push(a: list[int], x: int) -> int:
    if x > 0:
        a.append(x)
    return x

@ensures(lambda result: result == 2)
def f(x: int) -> int:
    a = [1]
    maybe_push(a, x)
    return len(a)
"""
    )
    result, _ = check_source(source)
    assert result["status"] == "unknown", result
    assert result["abstract_state"]
    report = proven(source.replace("result == 2", "1 <= result <= 2"))
    assert report["effects"]["maybe_push"]["a"]["possible_append_counts"] == [0, 1]


def test_while_cannot_hide_mutation():
    source = """from pyrattle_verify import ensures, decreases, invariant

@ensures(lambda d: d["n"] == 1)
def write(d: dict[str, int]) -> int:
    d["n"] = 1
    return 0

@ensures(lambda result: result == 0)
def f(x: int) -> int:
    target = {"n": 0}
    while x > 0:
        invariant(x >= 0)
        decreases(x)
        write(target)
        x -= 1
    return 0
"""
    with pytest.raises(ValueError, match="inside while"):
        translate(ast.parse(source))


def test_variable_size_caller_selects_exact_view_for_negative_index():
    source = (
        HEADER
        + """
@requires(lambda a: len(a) == 2)
@ensures(lambda a, old_a: a[-1] == old_a[-1] + 1)
def bump(a: list[int]) -> int:
    n = a[-1]
    a[-1] = n + 1
    return 0

@ensures(lambda items, old_items: len(items) == len(old_items))
def caller(items: list[int]) -> int:
    if len(items) == 2:
        bump(items)
    return len(items)
"""
    )
    report = proven(source)
    assert report["effects"]["caller"]["items"]["may_change_indices"] == [1]


def test_read_only_effect_and_old_value_after_local_rebind():
    source = (
        HEADER
        + """
@requires(lambda box: len(box) > 0)
@ensures(lambda old_box, result: result == old_box[0])
def head(box: list[int]) -> int:
    items = box
    box = [0]
    box.append(17)
    return items[0]

@requires(lambda xs: len(xs) > 0)
@ensures(lambda result, xs: result == xs[0])
def caller(xs: list[int]) -> int:
    return head(xs)
"""
    )
    report = proven(source)
    assert report["effects"]["head"]["box"] == {
        "may_change_indices": [],
        "possible_append_counts": [0],
    }


def test_guarded_postcondition_is_not_unconditional():
    source = (
        HEADER
        + """
@ensures(lambda d, result: "amount" not in d or result == d["amount"])
def read(d: dict[str, int]) -> int:
    return d.get("amount", -1)

@requires(lambda values: "amount" not in values)
@ensures(lambda result: result == 0)
def caller(values: dict[str, int]) -> int:
    return read(values)
"""
    )
    report, _ = check_source(source)
    assert report["status"] == "unknown", report
    assert report["function"] == "caller"


def test_conditional_frames_cover_actual_nested_mutations(tmp_path):
    """At least one shape-compatible frame must cover every observed change."""
    for first, second in product([-3, -2, -1, 0, 1, 2], repeat=2):
        s = f"""from pyrattle_verify import requires, ensures

@requires(lambda a: len(a)>=3)
@ensures(lambda a: len(a)>=3)
@ensures(lambda log: len(log)>=1)
def apply(a: list[int], log: dict[str,int], x: int) -> int:
    alias = a
    alias[{first}] = x
    if x > 0:
        a.append(x)
        log["plus"] = x
    else:
        log["other"] = x
    alias[{second}] = x + 1
    return x

@requires(lambda v: len(v)>=3)
@ensures(lambda v: len(v)>=3)
@ensures(lambda records: len(records)>=1)
def caller(v: list[int], records: dict[str,int], x: int) -> int:
    apply(v,records,x)
    return apply(v,records,-x)
"""
        checked = fixture(tmp_path, s)["caller"]
        fn = translate(ast.parse(s))[-1]
        for n, x in product([3, 4, 5, 6, 7, 11, 30, 1000], [-125, -3, 0, 10, 23]):
            before = list(range(n))
            items = before.copy()
            initial = {"a": 9, "other": 330}
            log = initial.copy()
            checked(items, log, x)
            changed = {i for i in range(n) if items[i] != before[i]}
            keys = {key for key in log if initial.get(key) != log[key]}
            size = n if n < fn.info.prefix + fn.info.suffix else None
            assert any(
                f.size == size
                and changed <= {i % n for i in f.slots}
                and len(items) - n == f.appended
                and keys <= set(f.keys)
                for f in fn.frames
            ), (s, fn.frames, n, x)
