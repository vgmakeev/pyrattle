# Contract patterns

## Bounds and results

```python
from typing import Annotated
from pydantic import Field
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda used, result: used + result == 100)
def remaining(used: Annotated[int, Field(ge=0, le=100)]) -> Annotated[int, Field(ge=0)]:
    return 100 - used
```

For [stdlib records](../../../../examples/dataclasses_stdlib.py), use `@dataclass(frozen=True)`, optionally with `slots=True`. Keep fields required. Put one rejecting comparison per `if` in `__post_init__` and raise `ValueError`. Use `Annotated[Decimal, 2]` for a fixed scale without Pydantic. Compare identifiers directly and use `len(code)` for a Unicode length check. [Examples](../../../../examples/strings_ownership.py)

Input bounds constrain callers and output bounds become goals. For structured data use a strict, frozen `BaseModel`. Use `revalidate_instances="always"` when accepting existing instances. Keep after-validators to a supported integer comparison, a literal `ValueError` and `return self`. Construct output models with named fields. See [intervals and receipts](../../../../examples/pydantic_models.py). A frozen model can still contain a mutable list.

## Standard type projections

- Use named imports and a plain `Enum`, `IntEnum` or `StrEnum` with distinct literal values. Compare members of the same class. Use a consistent order for `Literal["USD", "EUR"]`. Prove each transition with an explicit postcondition as in [orders](../../../../examples/enums_fsm.py).
- For [time intervals](../../../../examples/temporal.py), require nonnegative durations and headroom before addition. Use `datetime(..., tzinfo=UTC)` and check `self.start.tzinfo is not UTC` in a rejecting Pydantic guard. Order windows by start before calling `windows_disjoint`.
- For [money](../../../../examples/money_decimal.py), use `Annotated[Decimal, Field(decimal_places=2, ge=0)]` and `Decimal("0.01")`. Keep the same scale across all operands and leave room in the 18-digit coefficient for intermediate sums. Require matching currencies. To divide cents, set `cents = int(amount * 100)`, prove `people > 0`, then check `share * people + cents % people == cents` and the remainder bounds. Plain `amount // people` truncates in whole currency units.
- Run `uv run pyrattle check --wp-only --json --z3 off`. Mutate a transition, reverse an interval or lose one cent and confirm a failed WP goal. Exercise the original values through `@verified` as well.

## Induction and quantification

```python
from pyrattle_verify import decreases, ensures, invariant, requires

@requires(lambda items: all(x >= 0 for x in items))
@ensures(lambda result: result >= 0)
def total(items: list[int]) -> int:
    i = 0
    value = 0
    result_sum = 0
    while i < len(items):
        invariant(0 <= i <= len(items) and result_sum >= 0 and all(x >= 0 for x in items))
        decreases(len(items) - i)
        value = items[i]
        result_sum += value
        i += 1
    return result_sum
```

This guarantee allows a constant zero implementation. Add the intended functional relation where expressible and test for surviving mutations. For in-place updates split the [processed prefix and untouched suffix](../../../../examples/quantifiers.py) with `range(i)` and `range(i, len(items))`. Remember that `all` holds for an empty domain. Prove nonemptiness separately before reading the first element.

For an [existential decision](../../../../examples/builtins_aggregates.py), specify `result == any(x < 0 for x in items)`. Bound a prefix with `0 <= i <= len(items)`. To verify an append, relate `sum(items)` to `sum(old_items) + v`.

For [direct recursion](../../../../examples/recursion.py) put `decreases(n)` first, prove `n >= 0` and handle zero before recursion. At every self call prove all entry conditions again and strict descent. Mathematical termination leaves CPython’s recursion limit in force.

## State and arithmetic

- Use `Annotated[list[int], Field(min_length=1)]` for nonempty inputs. Prove `-len(xs) <= i < len(xs)` before indexed access or removal. Test both endpoints and adjacent failures.
- Use separate objects for mutable parameters, including two lists or two dictionaries. Outermost `@verified` rejects identical arguments before the first write. Local `alias = xs` intentionally shares a cell. Name the entry snapshot `old_xs` in `@ensures`. State frame conditions for any value a caller must retain. See [transfers](../../../../examples/safety_shield.py).
- Use literal keys and an explicit presence or default rule for `dict[str, int]`. See [record_payment](../../../../examples/state.py). General maps and arbitrary key types are outside the model.
- Establish `b > 0` before `a // b` or `a % b`. Check `0 <= a % b < b` and `(a // b) * b + a % b == a`. See [bill splitting](../../../../examples/arithmetic_divmod.py).

## Records and symbolic keys

- [Return a variant](../../../../examples/unions_nested.py) directly. Use `isinstance(result, Ok) == (n >= 0)` for the tag and a guarded equality for the payload. Consume a union argument with a direct `isinstance` branch or exhaustive class patterns. Use keyword patterns for Pydantic records.
- Declare a child record before its parent. Give the child a construction guard and assert the complete path, such as `result.shipping.code == order.shipping.code`. For a record list, pair `all(row.quantity >= 0 for row in items)` with `sum(row.quantity for row in items)`. Use [weighted sums](../../../../examples/record_lists.py) for multiple fields from the same row. After `items.append(LineItem(price, qty))`, relate the returned sum to `sum(x.price * x.qty for x in old_items) + price * qty`. For replacement, prove the index is valid and subtract the old row's contribution.
- Use exact [bytes](../../../../examples/binary_receipts.py) for opaque data. Check a literal prefix with `data.startswith(b"PR\x00")`. Include a short input, a trailing NUL and an incorrect digest in tests. Keep byte equality separate from claims about how the digest was computed.
- [Prove membership](../../../../examples/sets_dicts_graphs.py) before `d[k]` or `s.remove(k)`. Use `d.get(k, 0)` or `s.discard(k)` only if absence is legal. Use `old_roles <= roles` to preserve all previous members. Supply distinct mutable arguments.
- For a ranked edge require both endpoint memberships, both rank entries and strict increase. Test removal of the strict inequality with equal ranks.

## Alternatives and helper contracts

The [0.1.7 replay](../../../../docs/ir-rules.md#coverage-and-trust) covers 141 functions in 51 modules and 637 declarations.

- For [finite states](../../../../examples/enums_fsm.py), use `status in (State.OPEN, State.CLOSED)` for an input domain. For transitions, write `(before == State.OPEN and result == State.CLOSED) or (before == State.CLOSED and result == State.CLOSED)` when both source states must close. Test a wrong pair as well as an invalid tag.
- Combine pure comparisons inside `@requires`, `@ensures` or `invariant`. Keep each operand in the same projected domain. Use exact decimal literals, compatible scales and UTC timestamps. Give partial operations their own safety proof.
- Prefer positional calls with a fresh local for each intermediate value. Simple nesting such as `halve(cap(n))` is supported. Declare a relation between inputs and output strong enough for the next call. Remove just that relation and confirm that the failure moves to the caller.
- For a Boolean aggregate use `@ensures(lambda items, result: result == all(x >= 0 for x in items))` or its `any` counterpart. A wrapper may forward the same decision. A sum over nonnegative inputs needs a quantified precondition.
- Run `uv run --no-sync pyrattle audit examples/enums_fsm.py --json --z3 off`. Check individual edits and the proof control. An inconclusive edit is not a proof of equivalence.

For CI-only deployments, copy the [guarded import](../../../../examples/optional_dependency.py) before any definitions. Preserve named imports and inert fallbacks. Test the absent-package path separately. It performs no contract checks.
