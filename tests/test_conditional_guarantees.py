"""Implications in scalar postconditions are checked against entry values."""

import pytest

from pyrattle_verify.backend import check_source, prove, verify

SOURCE = """from pyrattle_verify import ensures
@ensures(lambda x, result: not (x > 0) or result == x)
@ensures(lambda result: result >= 0)
def fee(x: int) -> int:
    return x if x > 0 else 0
"""

CALLER = """
@ensures(lambda result: result >= 0)
def wrap(x: int) -> int:
    return fee(x)
"""


def test_guard_must_be_supplied_to_the_kernel(tmp_path):
    file = tmp_path / "Lib.antt"
    report, _ = check_source(SOURCE, file, z3_mode="off", require_ir=True)
    assert report["status"] == "proven"
    artifact = file.read_text()
    corrupt = artifact.replace(" condition0)", " (of_nat 0))")
    assert corrupt != artifact
    assert prove(corrupt, report["declarations"])["status"] != "proven"


def test_caller_only_receives_unconditional_facts():
    report, _ = check_source(SOURCE + CALLER, z3_mode="off", require_ir=True)
    assert report["ir_checked"] == ["fee", "wrap"]
    wrong = CALLER.replace(
        "lambda result: result >= 0", "lambda x, result: result == x"
    )
    report, _ = check_source(SOURCE + wrong, z3_mode="off", require_ir=True)
    assert report["status"] == "unknown"
    assert report["function"] == "wrap"


def test_guard_checks_input_before_reassignment():
    wrong = SOURCE.replace("return x if x > 0 else 0", "x = 0\n    return x")
    report, _ = check_source(wrong, z3_mode="off", require_ir=True)
    assert report["status"] == "disproven"
    assert report["obligation"] == "ensures at line 2"
    assert report["inputs"]["x"] > 0 and report["result"] == 0


@pytest.mark.parametrize(
    "source",
    [
        SOURCE.replace("not (x > 0)", "not (result > 0)"),
        SOURCE.replace("import ensures", "import ensures, requires").replace(
            "@ensures(lambda x, result: not (x > 0) or result == x)",
            "@requires(lambda x: not (x > 0) or x < 10)",
        ),
    ],
)
def test_invalid_implications_are_rejected(source):
    with pytest.raises(ValueError):
        check_source(source, z3_mode="off", require_ir=True)


def test_call_cites_matching_guard_premises_and_keeps_unconditional_posts():
    caller = """
@ensures(lambda result: result == 0)
def wrap(y: int) -> int:
    if 0 < y <= 100:
        amount = fee(y)
        return amount - y
    return 0
"""
    guarded = SOURCE.replace("not (x > 0)", "not (0 < x <= 100)")
    report, functions = check_source(guarded + caller, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    assert functions[-1].call_guards == {0: {0: (0, 1)}}
    missing = caller.replace("if 0 < y <= 100:", "if 0 < y:")
    report, functions = check_source(guarded + missing, z3_mode="off", require_ir=True)
    assert report["status"] == "unknown", report
    assert not functions[-1].call_guards


def test_guard_does_not_leak_to_another_call_on_sibling_path():
    caller = """
@ensures(lambda y, result: result == y)
def wrap(y: int) -> int:
    if y > 0:
        return fee(y)
    return fee(y)
"""
    report, functions = check_source(SOURCE + caller, z3_mode="off", require_ir=True)
    assert report["status"] == "unknown", report
    assert report["inputs"]["y"] <= 0
    assert functions[-1].call_guards == {0: {0: (0,)}}


def test_swapped_explicit_guard_proofs_fail_in_the_kernel():
    # Branch facts use identical omega tactics. Swap two distinct proof
    # variables from the caller's preconditions to change the actual artifact.
    guarded = SOURCE.replace("import ensures", "import ensures, requires").replace(
        "not (x > 0)", "not (0 < x <= 100)"
    )
    caller = """
@requires(lambda y: 0 < y <= 100)
@ensures(lambda y, result: result == y)
def wrap(y: int) -> int:
    return fee(y)
"""
    report, functions = check_source(guarded + caller, z3_mode="off", require_ir=True)
    assert report["status"] == "proven", report
    functions[-1].call_guards[0][0] = (1, 0)
    corrupted = verify(functions, require_ir=True, z3_mode="off")
    assert corrupted["status"] == "unknown" and corrupted["stage"] == "ir"
