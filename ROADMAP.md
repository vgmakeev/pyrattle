# PyRattle roadmap

## Three layers

1. **Core AnTT WP** in [wp_checker.py](src/pyrattle_verify/wp_checker.py) defines `Code`, `run`, `wp`, `sound`, `total` and `induct`. Keep domain knowledge out of these rules.
2. **Standard Python Type Models** in [models/](src/pyrattle_verify/models/) specify representations, bounds and runtime guards. Enums and literals use finite tags, dates use ordinals, UTC timestamps and durations use microseconds, and fixed decimals use minor units. New projections need checked arithmetic, a boundary test and a rejected mutation.
3. **Application & Framework Protocols** describe [business rules](examples/money_decimal.py), validated records and [adapter contracts](examples/framework_boundaries.py). An adapter implementation remains a separate trust assumption.

The first layer proves properties of the emitted program. The second layer is trusted to preserve the Python meaning of each operation. The third supplies the specification to prove.

## Acceptance baseline

Run the following commands in a [configured checkout](README.md#try-it).

```sh
./scripts/check-certificates.sh
uv run --no-sync pyrattle check --wp-only --z3 off --json
uv run --no-sync python -m scripts.rattle_port.parity --check
```

| Check | Acceptance criterion |
|---|---|
| [Whole-function proofs](docs/ir-rules.md#coverage-and-trust) | 41 modules, 107 functions, identical `wp_checked` and `ir_checked` sets, zero unchecked. Replay every artifact with a fresh kernel check. |
| Direct weakest preconditions (WP) | The same functions pass without path obligations or Z3. Replay the standalone bundle with one shared soundness theorem, no holes and no added axioms. |
| [Additional path certificates](docs/ir-certificates.md) | The default run also checks 703 path obligations for 71 of the functions. The other 36 use direct WP. |
| [Rattle parity](docs/parity.md) | Reproduce the pinned 21-scenario matrix. Keep reference-machine observations, Python proofs and upstream proof verdicts separate. |

The [Python frontend](docs/python-semantics.md) and its translation to AnTT remain trusted. Independent source-expression and loop checks have narrower coverage. The [threat model](docs/threat-model.md) records the assumptions about Python, validation and external adapters.

## Next milestones

1. **Release and CI.** Build the verifier and platform wheels from the pinned sources. Run the [isolated wheel check](docs/wheel-check.md) and complete example replay on macOS arm64 and Linux x86-64. Publish the supported interpreter matrix, checksums and reproducible commands. Exercise optional Z3 separately. Only kernel acceptance can establish a proof.
2. **Translation assurance.** Expand source-to-IR comparisons to additional loops, calls and collection operations. For each construct include a working example, a faulty variant and a tampered proof. Keep unreachable abstract counterexamples at `unknown`. Reject unsupported constructs in strict mode.
3. **Stronger contracts.** Track changed behavior separately from proof coverage using the [contract auditor](docs/contract-audit.md). Review surviving mutations against the intended specification. Treat acceptance of an invalid theorem as a release blocker.
4. **Language coverage.** Prioritize [open semantic gaps](docs/capabilities.md#what-remains-to-approach-rattle) with paired examples and explicit assumptions. Record upstream proof verdicts only after running the pinned Rattle verifier.

The [parity harness](docs/parity.md) compares a fixed set of Rattle and Python programs. Its reference-machine observations are separate from the application checker’s proof coverage.
