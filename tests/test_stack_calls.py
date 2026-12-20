"""Resizing calls must preserve before-state references and post-call aliases."""

import runpy
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/stack_calls.py"
SOURCE = EXAMPLE.read_text()


def strict(source):
    return check_source(source, require_ir=True, z3_mode="off")[0]


def test_resize_sequence_and_corrupt_snapshot(tmp_path):
    path = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, path, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["take_top", "push_back", "swap_top"]
    effects = report["effects"]
    assert effects["take_top"]["stack"]["possible_removal_counts"] == [1]
    assert effects["push_back"]["stack"]["possible_append_counts"] == [1]
    assert effects["swap_top"]["stack"]["may_change_indices"] == [1]
    stack = [7, 11]
    assert runpy.run_path(str(EXAMPLE))["swap_top"](stack, 23) == 11
    assert stack == [7, 23]
    proof = path.read_text()
    corrupt = proof.replace("x0 x1 x2 x2 (of_nat 2) x0", "x0 x1 x2 x1 (of_nat 2) x0", 1)
    assert corrupt != proof
    assert prove(corrupt, report["declarations"])["status"] == "unknown"


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("len(stack) == 2", "len(stack) >= 2"),
        ("len(stack) == 1", "len(stack) > 0"),
        (
            "    return previous",
            "    take_top(stack)\n    push_back(alias, value)\n    return previous",
        ),
    ],
)
def test_repeated_resizes_and_variable_length_callees(before, after):
    report = strict(SOURCE.replace(before, after, 1))
    assert report["status"] == "proven", report
    assert not report["ir_unchecked"]


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("return previous", "return value"),
        ("push_back(stack, value)", "take_top(stack)"),
        ("push_back(stack, value)", "push_back(stack, value + 1)"),
        ("stack.append(value)", "stack.append(value + 1)"),
        ("return previous", "return stack.pop()"),
    ],
)
def test_broken_resize_blocks_success(before, after):
    report = strict(SOURCE.replace(before, after))
    assert report["status"] in {"unknown", "disproven"}, report
    if after == "take_top(stack)":
        assert report["obligation"] == "requires take_top"


def test_multi_slot_change_and_removal_binders():
    source = """from pyrattle_verify import ensures,requires

@requires(lambda items: len(items)==3)
@ensures(lambda items, n: items[0] == n and len(items)==1)
@ensures(lambda result, old_items: result == old_items[-2])
def shrink(items:list[int],n:int)->int:
    items[0]=n
    items.pop()
    return items.pop()

@requires(lambda items: len(items)==1)
@ensures(lambda items,n: items[0]==n and items[1]==n+1 and items[2]==n+2)
@ensures(lambda items: len(items)==3)
@ensures(lambda result: result==3)
def grow(items:list[int],n:int)->int:
    items[0]=n
    items.append(n+1)
    items.append(n+2)
    return len(items)

@requires(lambda items: len(items)==3)
@ensures(lambda result, old_items: result == old_items[1])
@ensures(lambda items,n: items[0]==n and items[1]==n+1 and items[2]==n+2)
def replace_all(items:list[int],n:int)->int:
    alias=items
    old=shrink(items,n)
    grow(alias,n)
    return old
"""
    report = strict(source)
    assert report["status"] == "proven", report
    assert report["effects"]["shrink"]["items"]["possible_removal_counts"] == [2]
    assert report["effects"]["grow"]["items"]["possible_append_counts"] == [2]


def test_dynamic_suffix_survives_successive_calls():
    source = """from pyrattle_verify import ensures, requires
@requires(lambda values: len(values)>=1)
@ensures(lambda values,old_values:len(values)==len(old_values)-1)
@ensures(lambda result,old_values:result==old_values[-1])
def last(values:list[int])->int:
    return values.pop()

@requires(lambda data:len(data)>=3)
@ensures(lambda data,old_data:len(data)==len(old_data)-2)
@ensures(lambda result,data:result==data[-1])
def twice(data:list[int])->int:
    last(data)
    last(data)
    return data[-1]
"""
    report = strict(source)
    assert report["status"] == "proven", report
    assert report["effects"]["twice"]["data"]["possible_removal_counts"] == [2]
