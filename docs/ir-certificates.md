# Additional path certificates

The [WP checker](ir-rules.md#program-semantics) proves properties of the emitted program. In the default mode a second route also checks eligible IR fragments using symbolic paths. This page describes that route. See [coverage and trust](ir-rules.md#coverage-and-trust) for the current counts.

## Reproduce the proof

```sh
out=$(mktemp -d)
uv run pyrattle check examples/distance.py --z3 off --json --emit "$out/Distance.antt"
uv run pyrattle check examples/distance.py --wp-only --z3 off --json
```

In [distance](../examples/distance.py), let d = x − y. The [symbolic executor](../src/pyrattle_verify/symbolic.py) proves each guarantee separately for d < 0 and for d ≥ 0. The [certificate encoder](../src/pyrattle_verify/certificates.py) reconstructs the conditional result from the IR. For the first guarantee the target is

```text
∀ x y ∈ ℤ, 0 ≤ cond (d < 0) (−d) d
```

Boolean elimination splits the actual test. Each branch derives the corresponding inequality and applies its path theorem. The final statement has no extra branch assumption. [Mutation tests](../tests/test_ir_certificates.py) check the connection between path goals and the reconstructed result.

## Control flow and indexing

The [control encoder](../src/pyrattle_verify/control_certificates.py) preserves short-circuit evaluation. A guarded access needs bounds only where Python evaluates it. For a fixed list of length n, a legal signed index lies in [−n, n). The encoder selects a cell after normalizing negative positions. [Tests](../tests/test_control_certificates.py) cover endpoint errors, distinct lists with equal contents and substitutions of unrelated bounds proofs.

## Calls and local state

The [state encoder](../src/pyrattle_verify/state_certificates.py) retains a root for each input collection through local rebinding. Writes affect that root and its aliases. An `old_` binding keeps the entry snapshot. In [effects](../examples/effects.py), postconditions and inferred frames describe observable changes across calls. The encoder checks accesses and call preconditions and reconstructs the returned value and final state. See [state mutations](../tests/test_state_certificates.py), [effect semantics](python-semantics.md#effects-across-calls) and the [WP rule for calls](ir-rules.md#calls-with-mutable-arguments).

## Loops

The [loop encoder](../src/pyrattle_verify/loop_certificates.py) separates invariant entry, preservation, progress and exit. The [nested encoder](../src/pyrattle_verify/nested_certificates.py) keeps the inner exit distinct from the outer back edge. The [WP loop rule](ir-rules.md#inductive-while) independently checks an entire step program, including heap operations.

## Translation equality

- `translation_checked` identifies functions with an extra equality between a [source expression](../src/pyrattle_verify/source_expression.py) and the reconstructed IR result. [Tests](../tests/test_source_expression.py) perturb comparisons, argument order and proofs.
- `stack_step_checked` compares projected stack state after a single iteration with an independently encoded update. It covers one step under its assumptions.
- `while_translation` records a structural comparison of source and lowered loops. A skipped comparison supplies no evidence.

These checks leave parsing, contract extraction and general CPython behavior in the [trusted boundary](threat-model.md).

## Coverage and CI

Use [check-certificates.sh](../scripts/check-certificates.sh) for replay. Inspect `ir_checked`, `ir_unchecked` and `wp_checked` per module. Direct `--wp-only` bypasses symbolic paths. The diagnostic `--paths-only` mode permits incomplete coverage and is unsuitable as the release gate.
