"""Check LIFO semantics, nonempty obligations and mutations through aliases."""

import ast
import runpy
from pathlib import Path

import pytest

from pyrattle_verify.backend import check_source, prove, verify
from pyrattle_verify.frontend import translate

EXAMPLE = Path(__file__).resolve().parents[1] / "examples" / "stack.py"
SOURCE = EXAMPLE.read_text()
HEADER = """from pyrattle_verify import ensures, requires
@ensures(lambda result: result == 0)
def stack(n: int) -> int:
    items = [n]
    alias = items
"""


def strict(source):
    return check_source(source, require_ir=True, z3_mode="off")[0]


def test_stack_examples_and_proof_corruption(tmp_path):
    artifact = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, artifact, require_ir=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert report["ir_checked"] == ["pop_latest", "take_top", "swap_top"]
    assert report["effects"]["take_top"]["stack"]["possible_removal_counts"] == [1]
    assert report["effects"]["swap_top"]["stack"]["may_change_indices"] == [1]
    api = runpy.run_path(str(EXAMPLE))
    data = [7, 13]
    assert api["swap_top"](data, 22) == 13 and data == [7, 22]
    assert api["take_top"](data) == 22 and data == [7]
    text = artifact.read_text()
    bad = text.replace("(goal0 x0)", "(goal1 x0)")
    assert bad != text
    assert prove(bad, report["declarations"])["status"] == "unknown"


def test_pop_through_alias_then_guard_empty():
    report = strict(
        HEADER
        + """    alias.pop()
    if len(items)>0:
        return items.pop()
    return len(alias)
"""
    )
    assert report["status"] == "proven", report


def test_exhausted_local_stack_replays(tmp_path):
    source = HEADER + "    items.pop()\n    return alias.pop()\n"
    report = strict(source)
    assert report["status"] == "disproven" and report["obligation"] == "pop nonempty"
    path = tmp_path / "case.py"
    path.write_text(source)
    with pytest.raises(IndexError):
        runpy.run_path(str(path))["stack"](**report["inputs"])


def test_empty_input_stack_fails_strictly():
    report = strict("""from pyrattle_verify import ensures, requires
@requires(lambda values: len(values)==0)
@ensures(lambda result: result==0)
def take(values:list[int])->int:
    return values.pop()
""")
    assert report["status"] == "disproven" and report["inputs"] == {"values": []}, (
        report
    )


def test_changed_state_against_old_path_theorems():
    original = translate(ast.parse(SOURCE))
    changed = translate(
        ast.parse(SOURCE.replace("stack.append(value)", "stack.append(value+1)"))
    )
    changed[-1].goals = original[-1].goals
    report = verify(changed, require_ir=True, z3_mode="off")
    assert report["status"] == "unknown" and report["stage"] == "ir", report


@pytest.mark.parametrize(
    "body",
    [
        "items.pop(index=n)",
        "while n>0:\n        items.pop()",
        "cache = {'k': n}\n    cache.pop()",
    ],
)
def test_unsupported_pop_forms(body):
    with pytest.raises(ValueError):
        translate(ast.parse(HEADER + "    " + body + "\n    return 0\n"))


def test_net_shrink_cannot_silently_reuse_previous_call_frame():
    source = (
        SOURCE
        + """
@requires(lambda stack:len(stack)==2)
@ensures(lambda result:result==2)
def caller(stack:list[int])->int:
    take_top(stack)
    return len(stack)
"""
    )
    report = strict(source)
    assert report["status"] == "unknown" and report["result"] == 1, report
    assert strict(source.replace("result==2", "result==1"))["status"] == "proven"
