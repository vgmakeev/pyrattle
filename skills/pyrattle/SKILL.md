---
name: pyrattle
description: Write and review PyRattle contracts on Python functions, Pydantic models and Protocol clients. Use for pyrattle check or audit failures, WP coverage and contract-strength reviews.
---

# PyRattle

Start at the project root with an installed AnTT binding. In the source tree, [AGENTS.md](../../AGENTS.md) lists setup and acceptance commands.

## Verify the rule

1. Identify the intended output, observable mutations and legal inputs. Preserve the failing example. Keep external calls behind [contracted protocols](references/frameworks.md).
2. Use [typed patterns](references/patterns.md) for `Annotated` bounds, strict Pydantic models, heap snapshots, quantified loops and recursion. State a *relation* between arguments and results. For `//` and `%`, prove the divisor positive before each operation.
3. Run the fast check on the changed module, then the project gate and an audit on the affected contract. Replace the example path with the actual target.

```sh
uv run pyrattle check examples/pricing.py --cache --wp-only --json --z3 off
uv run pyrattle check --no-cache --json --z3 off
uv run pyrattle audit examples/pricing.py --json --z3 off
```

The example audit intentionally finds a weak specification. Use `[tool.pyrattle]` with `include` and `strict = true` to cover every selected file. Review exclusions, unmarked files and module counts. Without explicit selection, discovery may miss a file. A file-level result cannot certify a whole directory.

For typed exceptions, declare the protocol cleanup hooks and prove both the closed state and the effect that distinguishes commit from rollback. For a union, check both variants, including the failure value. For symbolic maps, guard subscript access with membership and preserve entry snapshots. See [cleanup](references/frameworks.md#checked-cleanup) and [structured inputs](references/patterns.md#records-and-symbolic-keys).

## Decide what to change

- Require exit 0, `status == "proven"`, the expected names in `wp_checked` and empty `ir_unchecked`. Inspect `diagnostics`, including warnings on success. The [diagnostic guide](references/errors.md) maps failure kinds to the next edit.
- Direct WP omits symbolic paths. Retry the default mode for extra source comparisons and witnesses. An audit checks mutation survival separately. Report incomplete coverage and adapter assumptions.
- Keep a concrete permitted input. Never add contradictory premises, bypass checks, erase an effect or weaken a postcondition to obtain a green result. A changed requirement deserves an explicit contract review.
- Require the intended mutation to fail for the expected reason. Recheck the repaired source and exercise Python boundary behavior. A missing tool or type error is insufficient evidence that a proof rejected the mutation.

Use outermost `@verified` where runtime identity, disjointness or protocol checks matter. It runs verification at import by default. Set `PYRATTLE_VERIFY_ON_IMPORT=0` only when a separate gate checks the same code. Require `cached: false` for fresh reports. Plain contract decorators check concrete calls. See [the threat model](../../docs/threat-model.md) before moving checks to CI only.
