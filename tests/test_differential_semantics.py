"""Compare generated, test-owned Python programs against their symbolic paths."""

import ast
from typing import Any

from hypothesis import given, settings
from hypothesis import strategies as st

from pyrattle_verify.frontend import translate

NUMBER = st.one_of(st.integers(-10, 10), st.integers(-(2**130), 2**130))
COMPARISON = st.sampled_from(["<", "<=", "==", "!=", ">=", ">"])
OP = st.sampled_from(["+", "-"])


def compare(body, x, y):
    # Only test-generated grammar and numbers enter compile. No file under
    # audit is imported, executed or evaluated by the auditor.
    source = "def f(x: int, y: int) -> int:\n    " + body
    scope: dict[str, Any] = {"__builtins__": {"int": int, "range": range}}
    exec(compile(source, "<generated-test>", "exec"), scope)  # noqa: S102 - fixed test grammar
    expected = scope["f"](x, y)
    tree = ast.parse(
        "from pyrattle_verify import ensures\n@ensures(lambda result: result == result)\n"
        + source
    )
    (fn,) = translate(tree)
    env = {"x0": x, "x1": y}
    actual = []
    for goal in fn.goals:
        if all(term.evaluate(env) for term in goal.facts):
            assert goal.claim.evaluate(env)
            if goal.result is not None:
                actual.append(goal.result.evaluate(env))
    assert actual == [expected]


@settings(max_examples=750, derandomize=True, deadline=None, database=None)
@given(
    NUMBER,
    NUMBER,
    NUMBER,
    COMPARISON,
    COMPARISON,
    OP,
    OP,
    st.sampled_from(["and", "or"]),
)
def test_signed_branches_and_comparisons(x, y, k, a, b, op1, op2, join):
    compare(
        f"""z = x {op1} y
    return z {op2} {k} if x {a} y {join} z {b} {k} else -z""",
        x,
        y,
    )


@settings(max_examples=250, derandomize=True, deadline=None, database=None)
@given(
    NUMBER, NUMBER, COMPARISON, COMPARISON, OP, st.sampled_from(["1", "-1", "2", "-2"])
)
def test_eager_sequence_snapshot_and_loop_edges(x, y, a, b, op, step):
    compare(
        f"""total = 0
    for item in [x, y, x - y][::{step}]:
        if item {a} x:
            break
        if item {b} y:
            continue
        total {op}= item
        x += 1
    else:
        total += 3
    return total""",
        x,
        y,
    )
