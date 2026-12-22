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
uv run --no-sync pyrattle check --no-cache --wp-only --z3 off --json
uv run --no-sync python -m scripts.rattle_port.parity --check
```

| Check | Acceptance criterion |
|---|---|
| [Whole-function proofs](docs/ir-rules.md#coverage-and-trust) | 51 modules, 141 functions, identical `wp_checked` and `ir_checked` sets, zero unchecked. Replay every artifact with a fresh kernel check. |
| Direct weakest preconditions (WP) | The same functions pass without path obligations or Z3. Replay the standalone bundle with one shared soundness theorem, no holes and no added axioms. |
| [Additional path certificates](docs/ir-certificates.md) | The default run also checks 704 path obligations for 72 of the functions. The other 69 use direct WP. |
| [Rattle parity](docs/parity.md) | Reproduce the pinned 21-scenario matrix. Keep reference-machine observations, Python proofs and upstream proof verdicts separate. |

The [Python frontend](docs/python-semantics.md) and its translation to AnTT remain trusted. Independent source-expression and loop checks have narrower coverage. The [threat model](docs/threat-model.md) records the assumptions about Python, validation and external adapters.

## 0.1.9 soundness hardening, partial Protocol semantics and adversarial suite

`Protocol` methods now lower as partial `Option`-valued implementations (`pcall`) so an uncalled contradictory method can never poison client theorems, and every `Protocol` contract is checked for both precondition satisfiability and postcondition realizability (`∀ u. pre → ∃ r. post`) while listing its quantified hypotheses in `protocol_laws`. Direct `--wp-only` enforces presence on `int | None` payload reads in `@ensures` and guards `post.when`. `Protocol` calls and `with` contexts are rejected inside `try`/`except` blocks, while top-level `with` supports explicit `raise` rollback propagation. Pydantic `BaseModel` schemas require `ConfigDict(frozen=True)`, runtime `Adapter` guards caller collections against mutation, `Decimal` proofs report the `precision >= 18` assumption, and `pyrattle replay` reports `statement_checked` with an explicit `--regenerate` verification mode. [tests/test_adversarial_soundness.py](tests/test_adversarial_soundness.py) adds a small-scope CPython oracle, evil-adapter runtime tests, anti-vacuity checks and `--wp-only`/default mode-parity checks.

## 0.1.8 AnTT witnesses, differential WP fuzzing and wheel releases

Failed WP obligations now decode abstract tactic counterexamples straight from AnTT `omega` and `grind` into Python parameter names and Layer 2 values (`Decimal`, `date`, `timedelta`, `Enum`, `Protocol` fields) even with `--z3 off`. [tests/test_differential_wp_fuzz.py](tests/test_differential_wp_fuzz.py) compares AnTT `normal_form` evaluation and WP verdicts against CPython across arithmetic, `Decimal`, collections and `try/except`. Release packaging adds multi-platform wheel builds and checksummed release artifacts.

## 0.1.7 optional imports and contract audits

[Guarded imports](docs/threat-model.md#optional-runtime-dependency) let a checked module run without the package. That deployment relies on external enforcement of the proof assumptions. [Transaction audits](examples/transaction_model.py) exercise nested call removal. The auditor reports verified survivors separately from concrete differences, with explicit reasons for partial coverage. The suite includes 44 source-expression equalities.

## 0.1.6 receipts and data models

[Receipts](docs/ir-rules.md#proof-receipts) bind proof bytes to source snapshots. [Binary values](examples/binary_receipts.py) preserve length and leading or trailing zero bytes. [Record lists](examples/record_lists.py) retain field correlations through a fold, append or indexed replacement. The independent return comparison covered 43 functions, including typed record constructors and division.

## 0.1.5 tools

[Try the CLI](README.md#try-it) with `doctor`, `demo` and `replay`. The [catalog](examples/README.md) lists every module and function in the acceptance suite. The [agent guide](AGENTS.md) explains skill discovery. The acceptance baseline and proof rules are unchanged.

## 0.1.4 coverage

[Boolean contracts](examples/enums_fsm.py) describe allowed input/output pairs. [Direct modular calls](examples/protocol_models.py) reuse the callee theorem in the caller's proof. Tests cover nested calls, one-hop imports, typed bounds, mutated transitions and weakened helper guarantees. The core soundness theorem is unchanged.

## 0.1.3 coverage

[Typed exits](examples/exceptions_context.py) distinguish explicit raises from normal completion and returns. [Record sums and projections](examples/unions_nested.py) check both variants, nested field invariants and read-only integer columns. [Functional maps](examples/sets_dicts_graphs.py) support symbolic keys, membership obligations and point updates. All three use direct WP and the existing core soundness theorem.

The next composition gaps are exceptional outcomes from adapter calls, payloads beyond integer records, multiple successive row updates and symbolic updates across calls. Keep each extension separate from claims about upstream equivalence.

## Next milestones

1. **Release and CI.** Build the verifier and platform wheels from the pinned sources. Run the [isolated wheel check](docs/wheel-check.md) and complete example replay on macOS arm64 and Linux x86-64. Publish the supported interpreter matrix, checksums and reproducible commands. Exercise optional Z3 separately. Only kernel acceptance can establish a proof.
2. **Translation assurance.** Expand source-to-IR comparisons to additional loops, calls and collection operations. For each construct include a working example, a faulty variant and a tampered proof. Keep unreachable abstract counterexamples at `unknown`. Reject unsupported constructs in strict mode.
3. **Stronger contracts.** Track changed behavior separately from proof coverage using the [contract auditor](docs/contract-audit.md). Review surviving mutations against the intended specification. Treat acceptance of an invalid theorem as a release blocker.
4. **Language coverage.** Prioritize [open semantic gaps](docs/capabilities.md#what-remains-to-approach-rattle) with paired examples and explicit assumptions. Record upstream proof verdicts only after running the pinned Rattle verifier.

The [parity harness](docs/parity.md) compares a fixed set of Rattle and Python programs. Its reference-machine observations are separate from the application checker’s proof coverage.
