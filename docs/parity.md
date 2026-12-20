# Rattle parity matrix

The matrix covers **21 scenarios**, comprising 12 positive scalar functions, one negative diagnostic and eight adapted programs from [Rattle revision 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests). The [machine-readable snapshot](parity.json) includes the original and generated functions, inputs that expose false guarantees, per-case observation digests and Bazel labels.

**Upstream proof verdicts remain unmeasured.** The local run used the original Rattle reference frontend and machine via AnTT. All 1,265 machine results across 18 scenarios agreed with CPython. PyRattle proved and replayed 20 positive Python scenarios. The three vector projections add 18 CPython checks of return values and final lists, counted separately. The reference machine evaluates code. It does not check the Rattle proofs.

## Scalar results

| Original function | Python name | Property checked by PyRattle | Concrete inputs | Input selection |
|---|---|---|---:|---|
| tactics · distance | distance | i16 range | 64 | Boundary grid |
| tactics · double | double | Twice the input | 128 | All admitted |
| tactics · double_by_lemma | double_by_lemma | Twice the input | 128 | All admitted |
| tactics · next | increment | u8 range | 9 | All admitted |
| tactics · previous | previous | u8 range | 255 | All admitted |
| tactics · two_less | two_less | u8 range | 254 | All admitted |
| tactics · gap | gap | Both unsigned bounds | 10 | Boundary grid |
| tactics · signed_gap | signed_gap | Both signed bounds | 10 | Boundary grid |
| wide · add | wide_add | Exact sum after widening | 25 | Boundary grid |
| width · add | word_add | Exact sum for 64-bit usize | 15 | Boundary grid |
| separate/a · max | larger | Both outcomes of the larger-value specification | 25 | Boundary grid |
| diamond/bottom · same | identity | Input preserved | 256 | All admitted |
| printing.sh · f | bad_boolean | False claim that the result equals 2 | 8 | All Boolean triples |

Eight functions have explicit return guarantees. The other four check the representable range of a single operation on each path. For example, the range proof of `distance` would also accept a function that always returned zero. For each positive row a second run excludes one reachable result with a new postcondition. Each of those 12 mutations yielded a concrete counterexample. The harness replays it against the decorated Python code and checks the actual returned value against the unmodified Rattle body. These injected exclusions are separate from the original negative example. The upstream printing test expects diagnostic fragments for open goals. PyRattle independently exhibits an input where the claim is false.

## Program results

Each [program adapter](../scripts/rattle_port/parity_cases.py) selects an
original function or literal source embedded in a test script at the pinned
revision. The snapshot records the original snippet, the reviewed Python
model and the exact machine extraction when available. The adapters check each Python model through WP. The comparison applies
only to the selected programs and inputs.

| Upstream test and function | Python name | Scope | Machine matches | Python probes |
|---|---|---|---:|---:|
| language/linked/mid · after_next | after_next | Resolve the two linked calls with the app's implementation, inline one in Python | 50 | 50 |
| prover/imports · checked | checked | Successful assertion domain, macros removed for machine execution | 10 | 10 |
| config/effort.sh · count | count | Original loop with Python invariant and measure `to - n` | 6 | 6 |
| config/effort.sh · down | down | Return seven by induction on `left` | 6 | 6 |
| config/recursion.rt · descend | descend | Return zero by induction. Python simplifies division of zero by two | 6 | 6 |
| programs/allowing/reading · double | double_items | Two bytes below 128, both updated without wrapping | 0 | 16 |
| programs/linear · main | ticket | Push a ticket, remove it at index zero and check the ring is empty | 0 | 1 |
| prover/facts · main | grow_rows | Project each row to a token and check the length at loop exit | 0 | 1 |

The call probes exhaust the selected input ranges. The two recursive programs
and counter use inputs 0, 1, 2, 3, 7 and 12. The proof covers each modeled
domain under its contract. The machine samples do not cover resource limits.
The reference harness accepts scalar invocations and cannot pass a mutable
Vec or observe its final contents. Rows with `machine_status=unsupported_vec`
have zero machine credit. Their list observations are compared with expected
values and the Python postconditions. No claim covers destructors, nested
row invariants or wrapping arithmetic outside the specified range.

For each of the eight programs a second Python source contains one mutation.
The checker must either disprove it or report a failed WP goal or abstract
obligation. The harness also requires an actual `ContractError` on a probe.
Four static results are `disproven` and four are `unknown`. A failed proof
alone cannot establish reachability. Each local row has
`upstream_verdict=not_run` unless upstream targets were explicitly run.

## Reproduction and CI

Use a checkout with the pinned sources under `reference/rattle` and the local AnTT binding installed. From the repository root run

```sh
uv run --no-sync python -m scripts.rattle_port.parity --check
```

The command checks the revision and clean source tree, uses the Rattle grammar to import the scalar functions and checks the pinned program adapters, runs ty and strict AnTT verification with Z3 disabled, rechecks proof artifacts, replays counterexamples, compares both executions and checks the complete report against the snapshot. Any mismatch exits unsuccessfully. The generated inputs, certificates, MIR, `inventory.json` and `matrix.json` are in `dist/parity`. Run without `--check` to inspect a changed profile before reviewing its new baseline.

On a configured [Rattle build host](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md) run

```sh
uv run --no-sync python -m scripts.rattle_port.parity --upstream --out dist/parity-upstream
```

This mode requires the original Bazel targets, including the diagnostic and effort driver tests. For program adapters a successful original target is recorded separately as `original_target_passed` with `upstream_verdict=adapter_not_verified`. Some original targets test execution or resource limits. It fails when Bazel is unavailable or a target fails. `crate_proof_passed` is an aggregate crate result. `diagnostic_test_passed` records the upstream test's own checks. Neither supplies an individual verifier verdict for an injected mutation.

## Scope

The [inventory](../scripts/rattle_port/parity_inventory.py) counts 1,256 tracked test files with the `.rt` extension. The grammar accepted 1,254. The two rejected files are recorded under `tests/errors`. There are 3,983 direct top-level functions in the parsed files, 578 with at least one clause and 447 with `ensures`. Methods, nested modules and macro expansions are outside that count. The 86 shell drivers are listed separately. The corpus includes syntax errors, unproved programs and other tests without a functional verdict. These numbers describe the inventory. The denominator for language parity remains open until the applicable scenarios have been classified.

The [importer](../scripts/rattle_port/parity_cases.py) uses an explicit fixture list. It renames isolated functions, models integer argument bounds and result ranges, unfolds two pinned mathematical definitions, uses 64-bit `usize`, and encodes Boolean inputs as 0 or 1. It rejects narrowing casts and nested arithmetic. The isolated machine comparison omits crate context, attributes, dependencies and proof tactics. The shipped Python checker works independently of this research harness.

A scenario counts as paired only after the original target has run, the translated property and domain have been reviewed, the required PyRattle verdict has been obtained, and the execution checks agree. The vector projections still need a machine harness with structured input and final-state observations. No claim about all CPython executions follows from the sampled grids.
