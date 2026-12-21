# Auditing Python contracts

Run `pyrattle audit` on a checked module or a project directory. It uses the same discovery rules as `check`. It reads Python source and never imports or executes the application. Named sibling dependencies are held fixed while the selected module is mutated. The target files are unchanged. One invocation may run ty, Ruff and AnTT many times for mutations and proposed contract changes.

```sh
uv run pyrattle audit examples/pricing.py --z3 off
uv run pyrattle audit examples/shipping.py --max-mutants 32 --json --z3 off
```

## What the result means

The `baseline` field records strict verification of the original module. If it fails, the original outcome is returned without mutation testing. Inspect `baseline.warnings` for one-way decisions and impossible acceptance conditions. The `assumptions` list includes the trusted translation to IR, the proof checker and any reported validation assumptions.

In JSON, `diagnostics` includes the function, location and hint for each
weak or unresolved mutation. A `weak_spec` entry carries the distinguishing
inputs, original result and mutant result under `counterexample`. Direct
WP functions can lack symbolic return paths. A failed WP goal has its own
`wp_rejected` category. A verified deletion or reordering of effect calls
produces a `survived` diagnostic even without a comparable return value.

The proof control replays the complete artifact in a fresh AnTT project. It substitutes an integer for the final proof and separately appends a theorem claiming x < x. Each rejection must identify the altered goal. The auditor uses the same kernel for replay, so correlated defects can still escape. A timeout or missing diagnostic makes this control inconclusive.

The auditor then changes one part of one function body at a time and rechecks the whole module. It can modify comparisons, arithmetic, negation, integer literals, short-circuit operations, branch decisions, loop jumps, argument order, adjacent assignments, effect calls and return values. Preconditions, postconditions, assertions, loop invariants and measures stay intact. The default limit is 32 edits per function. Increase it with `--max-mutants`. Each extra candidate can cost a whole-module verification. The higher cap covers multi-arm state machines that exceeded the previous 12 edits. The auditor stops at the configured limit for each function.

Look at `incomplete_reasons` at function, module and directory level even if the overall status is `weak_spec`. Values include `truncated`, `no_mutants`, `inconclusive` and `proof_control`. A failed original check is marked `baseline`. An empty directory selection reports `no_modules`. An empty list means no known coverage gap in that run. It says nothing about changes outside this finite mutation set.

| Mutation outcome | Evidence |
|---|---|
| `detected` | The changed module produced a concrete contract failure. Inspect the failing function and obligation, which can belong to a caller. |
| `wp_rejected` | AnTT rejected a certificate obligation. Inspect the function, obligation and goal index when available. This is evidence of proof rejection, without a claim of a concrete execution. |
| `survived` | An effect edit or symbolic mutation still verified. It may be equivalent. Review the intended outcome, call order and final state. No distinguishing input is claimed. |
| `weak_spec` | Both modules passed strict verification. The same admissible input produces different modeled return values. Both behaviors satisfy the written contracts. Decide which behavior the specification should require. |
| `inconclusive` | Timeout, unsupported mutation, unknown verdict without an identified WP rejection, or unresolved return equivalence. |

The search checks up to 64 pairs of different symbolic return expressions per mutation. It conjoins both path conditions and both input domains, asks for unequal results, then replays the candidate against the expression trees. It excludes paths with abstract call results or loop-head symbols. Z3 is optional. Without it the search uses small integers and neighbors of constants. The auditor handles call deletion and reordering separately. For example, require a closed transaction on exit and a notification counter increment to expose a missing commit or notification. A surviving swap can also indicate two intentionally commuting operations. Review the intended protocol before tightening the contract. Inputs listed in `inputs_not_in_postconditions` are syntactically absent from explicit postconditions. They may be irrelevant by design or constrained elsewhere.

For a typed enumeration the auditor substitutes other declared members for return values. For a nested call such as `halve(cap(n))` it can bypass the outer helper and test `cap(n)`. Review `variant-return` and `bypass-wrapper` rows alongside the original postconditions. The auditor also checks field and method arguments, switches `min` and `max`, and mutates literal byte prefixes. It avoids integer replacements for non-integer records and time values, commutative swaps and branch forcing that would discard type narrowing.

For a scalar projection, the auditor can search each field of a constructed record or each input variant independently. A `projection` labels the differing field or variant. For a one-hop local helper with a pure scalar return expression, the witness search can substitute that expression at a call. This search runs after verification and cannot change the proof verdict. `encoding: "projected integers"` uses the verifier’s tag indices, ordinals, offsets or minor units. No adapter runs during this search. Opaque effects, helpers or loops can leave only a symbolic survivor.

Run `pyrattle audit examples/transaction_model.py --json`. Removing the credit inside the context violates the balance guarantee. Removing that guarantee first lets the edited program finish in the correct phase without applying the credit. This is a `survived` edit and produces exit 1.

## Reviewing stronger contracts

When an edit exposes a `weak_spec`, look for `functions[].suggestion` in the JSON report. For example, the original discount range admits a version that ignores the agreed percentage. The auditor can propose these additional decorators before the function definition.

```python
@ensures(lambda percent, expected, result: not (percent != expected) or result == 0)
@ensures(lambda percent, expected, result: not (percent >= 0 and percent <= 100 and percent == expected) or result == percent)
```

The first condition requires a zero discount on disagreement. The second requires an agreed percentage in range to be returned unchanged. Neither condition specifies the exact behavior for an agreed percentage outside the range. Review that case separately. An implementation error could itself be encoded in a proposed rule. Check it against the business requirements before accepting it.

For plain integer functions the auditor builds equations from symbolic return paths. It uses distinguishing inputs to rank rules, tries dropping redundant guards, then selects up to eight rules covering different examples. It considers at most 24 concrete paths per function and skips long expressions or guards with more than eight comparisons. Abstract call results and induction variables are outside this search. A conditional postcondition has the form `not (input_comparisons) or result_comparison`. Input comparisons can be joined with `and`. The whole-function certificate binds the guard premises for this postcondition only. A plain integer caller can use a conditional guarantee when every normalized input comparison already occurs among the facts at that call. Each guard must have a proof in the whole-function certificate.

For a one-way boolean decision the auditor tries replacing `not result or conditions` with `result == (conditions)`. This adds a requirement to accept all matching inputs. The original implementation must already satisfy both directions.

A proposal has status `proven` only after the complete original module with the proposed decorators passes strict verification and at least one previously accepted mutation fails a new obligation with a concrete counterexample. Each function's proposal is checked independently. The report uses one-based source lines and indices.

| Field | Meaning |
|---|---|
| `insert_before_line` or `replace_lines` | Where to insert the decorators or which inclusive line range to replace. |
| `decorators` | The proposed set of Python decorators, in order. |
| `covered` and `total` | Confirmed rejections and total witnessed weak mutations for that function in this run. |
| `rejected_mutations` | Each entry identifies the mutation and failing decorator by index, plus the modeled inputs and changed result. The counterexample can differ from the original witness. |
| `review_required` | The developer decides whether the inferred behavior is intended. |

`skipped` and `inconclusive` carry a reason. The CLI never writes suggestions to source files. Proposals leave the original counts and exit code unchanged. After review, rerun `check` and `audit` on the combined changes. Even full detection of the generated mutations leaves other changes untested.

## Reading the exit code

| Code | Meaning |
|---|---|
| 0 | `no_findings` means all generated changes were detected or rejected by WP with no truncation or unresolved edits. The finite mutation set gives no guarantee of specification completeness. |
| 1 | A witnessed `weak_spec`, a surviving symbolic or effect mutation, a failed baseline (`disproven` or `inconsistent`), or `unsound` if an invalid proof control was accepted. |
| 2 | Incomplete audit, unknown result, unsupported source, no candidates or no discovered modules. |

Directory results keep all module reports, unmarked files and exclusions. A confirmed finding takes priority over an incomplete result. Inspect all counts even when a weakness is already known. Both `--paths-only` and `--emit` are unavailable in audit mode.

## Reproduce the example audit

```sh
mkdir -p dist/audit/fixtures
cp examples/pricing.py examples/shipping.py examples/batches.py examples/payment.py dist/audit/fixtures/
uv run pyrattle audit dist/audit/fixtures --z3 off --max-mutants 32 --json >dist/audit/full.json
```

This sample is expected to exit with code 1. Its range-only contracts deliberately leave business choices open. For example, `0 <= result <= 10` allows the shipping threshold to change. Adding a precise business rule is appropriate only if that rule is actually intended.

## Independent tests of the checker

```sh
uv run pytest -q tests/test_contract_audit.py tests/test_differential_semantics.py --hypothesis-show-statistics
```

The differential suite compares CPython with the symbolic return paths on 750 generated arithmetic and branching cases and 250 finite sequence and loop cases. Only fixed, test-owned templates are compiled. These tests run separately from the CLI and do not execute code from the audited project. They exercise the translation stage independently of the mutation search. The certificate tests also remove obligations and corrupt proof arguments. Neither test suite formally verifies the Python frontend.
