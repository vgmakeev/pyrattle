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

Input bounds constrain callers and output bounds become goals. For structured data use a strict, frozen `BaseModel`. Use `revalidate_instances="always"` when accepting existing instances. Keep after-validators to a supported integer comparison, a literal `ValueError` and `return self`. Construct output models with named fields. See [intervals and receipts](../../../examples/pydantic_models.py). A frozen model can still contain a mutable list.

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

This guarantee allows a constant zero implementation. Add the intended functional relation where expressible and test for surviving mutations. For in-place updates split the [processed prefix and untouched suffix](../../../examples/quantifiers.py) with `range(i)` and `range(i, len(items))`. Remember that `all` holds for an empty domain. Prove nonemptiness separately before reading the first element.

For [direct recursion](../../../examples/recursion.py) put `decreases(n)` first, prove `n >= 0` and handle zero before recursion. At every self call prove all entry conditions again and strict descent. Mathematical termination leaves CPython’s recursion limit in force.

## State and arithmetic

- Use `Annotated[list[int], Field(min_length=1)]` for nonempty inputs. Prove `-len(xs) <= i < len(xs)` before indexed access or removal. Test both endpoints and adjacent failures.
- Use separate objects for mutable parameters, including two lists or two dictionaries. Outermost `@verified` rejects identical arguments before the first write. Local `alias = xs` intentionally shares a cell. Name the entry snapshot `old_xs` in `@ensures`. State frame conditions for any value a caller must retain. See [transfers](../../../examples/safety_shield.py).
- Use literal keys and an explicit presence or default rule for `dict[str, int]`. See [record_payment](../../../examples/state.py). General maps and arbitrary key types are outside the model.
- Establish `b > 0` before `a // b` or `a % b`. Check `0 <= a % b < b` and `(a // b) * b + a % b == a`. See [bill splitting](../../../examples/arithmetic_divmod.py).
