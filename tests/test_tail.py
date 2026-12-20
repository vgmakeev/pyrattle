"""Sequential and indexed list removals keep the hidden middle intact."""

import ast
import runpy
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, verify
from pyrattle_verify.frontend import translate

TAIL = Path(__file__).resolve().parents[1] / "examples" / "tail.py"
SOURCE = TAIL.read_text()


def strict(source):
    return check_source(source, z3_mode="off", require_ir=True)[0]


def test_tail_operations_cover_short_and_arbitrarily_long_lists():
    report = strict(SOURCE)
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["take_pair", "replace_top"]
    assert report["effects"]["take_pair"]["items"]["possible_removal_counts"] == [2]
    api = runpy.run_path(str(TAIL))
    for n in (2, 3, 4, 5, 1000):
        before = list(range(n))
        data = before.copy()
        assert api["take_pair"](data) == sum(before[-2:])
        assert data == before[:-2]
        data = before.copy()
        assert api["replace_top"](data, -3) == before[-1]
        assert data == before[:-1] + [-3]


def test_second_pop_needs_its_own_nonempty_proof():
    report = strict(SOURCE.replace(">= 2", ">= 1"))
    assert report["status"] == "disproven" and report["obligation"] == "pop nonempty", (
        report
    )
    assert len(report["inputs"]["items"]) == 1


def test_old_path_theorems_do_not_certify_different_tail_order():
    original = translate(ast.parse(SOURCE))
    changed = translate(ast.parse(SOURCE.replace("last + previous", "previous - last")))
    changed[0].goals = original[0].goals
    report = verify(changed, z3_mode="off", require_ir=True)
    assert report["status"] == "unknown" and report["stage"] == "ir", report


def test_growth_and_alias_preserve_unknown_middle_and_new_last():
    report = strict("""from pyrattle_verify import ensures,requires
@requires(lambda data: len(data)>=3)
@ensures(lambda data,old_data: len(data)==len(old_data)-2)
@ensures(lambda data,old_data: data[0]==old_data[0])
@ensures(lambda data,result: data[-1]==result)
@ensures(lambda old_data,result: result==old_data[-3])
def tail(data:list[int])->int:
    alias=data
    data.pop()
    alias.append(99)
    data.pop()
    alias.pop()
    return data[-1]
""")
    assert report["status"] == "proven", report


@pytest.mark.parametrize("index", [-3, -2, 0, 1, 2])
def test_fixed_index_shifts_follow_python(index):
    i = index % 3
    kept = [j for j in range(3) if j != i]
    source = f"""from pyrattle_verify import ensures,requires
@requires(lambda a:len(a)==3)
@ensures(lambda a,old_a:len(a)==2 and a[0]==old_a[{kept[0]}] and a[1]==old_a[{kept[1]}])
@ensures(lambda old_a,result:result==old_a[{i}])
def remove(a:list[int])->int:
    alias=a
    return alias.pop({index})
"""
    report = strict(source)
    assert report["status"] == "proven", report
    assert report["effects"]["remove"]["a"]["may_change_indices"] == list(range(i, 2))


@pytest.mark.parametrize("index", [-4, -3, 0, 1, 2, 3])
def test_local_index_edges(index):
    expected = [2, 5, 7][index] if -3 <= index < 3 else 0
    report = strict(f"""from pyrattle_verify import ensures
@ensures(lambda result:result=={expected})
def take(x:int)->int:
    a=[2,5,7]
    b=a
    y=b.pop({index})
    assert len(a)==2
    return y
""")
    if expected:
        assert report["status"] == "proven", report
    else:
        assert report["status"] == "disproven" and report["obligation"].startswith(
            "index "
        ), report


def test_non_tail_removal_cannot_move_unknown_middle():
    source = SOURCE.replace("last = items.pop()", "last = items.pop(0)")
    with pytest.raises(ValueError, match="fixed list length"):
        translate(ast.parse(source))


def test_unrolled_pop_reserves_enough_suffix_to_cover_every_iteration():
    report = strict("""from pyrattle_verify import requires, ensures
@requires(lambda values: len(values)>=3)
@ensures(lambda result,old_values: result==old_values[-3])
def remove_two(values:list[int])->int:
    for _ in range(2):
        values.pop()
    return values[-1]
""")
    assert report["status"] == "proven", report
    assert report["effects"]["remove_two"]["values"]["possible_removal_counts"] == [2]
