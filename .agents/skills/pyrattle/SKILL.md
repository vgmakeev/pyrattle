---
name: pyrattle
description: Write and review PyRattle contracts on Python functions, Pydantic models and Protocol clients. Use pyrattle doctor, demo, check, replay and audit to diagnose failures and assess proof coverage and contract strength.
---

# PyRattle

Start at the project root with an installed AnTT binding. In the source tree, [AGENTS.md](../../../AGENTS.md) lists setup and acceptance commands.

## First run

1. Run `pyrattle doctor --strict --json`. Check `ready_for_verify`, the AnTT library path and both tool versions. Install optional Pydantic for modules that use it. The native probe checks a small proof.
2. In a fresh directory run `pyrattle demo --out my-check` and `pyrattle check my-check/checkout.py --wp-only --no-cache --emit checkout.antt`. Use the printed command to remove commit in a temporary copy. Expect a failed WP obligation. Audit the original to see why dropping notify survives.
3. Run `pyrattle replay checkout.antt --json`. Require `proven`, `kernel_checked: true`, zero holes and zero axioms. Compare the SHA-256 and declaration count with a trusted emission. Replay cannot establish which Python source generated the file.

## Carry a proof between environments

Use new filenames for both outputs. Keep the receipt in a trusted build or review channel. Copy the certificate beside it and pass the intended source explicitly in CI.

```sh
pyrattle check my-check/checkout.py --wp-only --emit verified.antt --manifest receipt.json --json
pyrattle replay --manifest receipt.json --source my-check/checkout.py --json
pyrattle replay --manifest receipt.json --source my-check/checkout.py --regenerate --json
```

Require `source_bytes_checked` (`source_checked`) as well as `kernel_checked`. Plain kernel-only replay reports `statement_checked: false`; pass `--regenerate` to re-emit the certificate from source and verify statement equality (`statement_checked: true`). A digest or statement mismatch means the input bytes, sibling set or certificate changed. Investigate the diff before generating a new receipt. See the [examples](../../../examples/README.md) for byte predicates and row updates.

## Optional deployment in 0.1.7

Use the [import guard](../../../docs/threat-model.md#optional-runtime-dependency) only when CI checks the exact source and the application enforces all boundary assumptions. In the fallback process no PyRattle checks run. Audit [the transaction example](../../../examples/transaction_model.py) with `pyrattle audit examples/transaction_model.py --json`. Check `incomplete_reasons` even on a finding. The default cap is 32 edits per function.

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

For typed exceptions, keep `Protocol` calls and `with` contexts outside `try`/`except` (place `commit` after `try`/`except`, or let `raise` inside top-level `with` trigger `rollback` and propagate). Declare `model_config = ConfigDict(frozen=True)` on Pydantic `BaseModel` schemas. For a union, check both variants, including the failure value. For symbolic maps, guard subscript access with membership and preserve entry snapshots. Inspect `protocol_laws` and `assumptions` (including the `Decimal` precision >= 18 and adapter frame requirements in CI-only mode). See [cleanup](references/frameworks.md#checked-cleanup) and [structured inputs](references/patterns.md#records-and-symbolic-keys).

## Decide what to change

- Require exit 0, `status == "proven"`, the expected names in `wp_checked` and empty `ir_unchecked`. Inspect `diagnostics`, including warnings on success. The [diagnostic guide](references/errors.md) maps failure kinds to the next edit.
- Direct WP omits symbolic paths. Retry the default mode for extra source comparisons and witnesses. An audit checks mutation survival separately. Report incomplete coverage and adapter assumptions.
- Keep a concrete permitted input. Never add contradictory premises, bypass checks, erase an effect or weaken a postcondition to obtain a green result. A changed requirement deserves an explicit contract review.
- Require the intended mutation to fail for the expected reason. Recheck the repaired source and exercise Python boundary behavior. A missing tool or type error is insufficient evidence that a proof rejected the mutation.

Use outermost `@verified` where runtime identity, disjointness or protocol checks matter. It runs verification at import by default. Set `PYRATTLE_VERIFY_ON_IMPORT=0` only when a separate gate checks the same code. Require `cached: false` for fresh reports. Plain contract decorators check concrete calls. See [the threat model](../../../docs/threat-model.md) before moving checks to CI only.
