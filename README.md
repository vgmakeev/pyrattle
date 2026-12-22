<p align="center">
  <img src="docs/assets/pyrattle.png" width="112" height="112" alt="PyRattle logo">
</p>
<h1 align="center">PyRattle</h1>
<p align="center">
  <a href="#try-it">Quickstart</a> ·
  <a href="examples/README.md">Examples</a> ·
  <a href="#reproduce-the-proofs">Proofs</a> ·
  <a href="docs/threat-model.md">Threat model</a> ·
  <a href="docs/contract-audit.md">Audit</a> ·
  <a href=".agents/skills/pyrattle/SKILL.md">Agent skills</a>
</p>

**Rattle-style formal verification for Python, powered by [AnTT](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt), the proof kernel behind Anthropic’s [Rattle](https://github.com/anthropics/rattle).**

Unit tests check a handful of examples. Bounded checkers search tiny domains (such as `-3..3` or `len <= 3`). **PyRattle proves that your rules hold across all valid inputs** — arbitrary integers, fixed-scale `Decimal` amounts, calendar dates, arbitrary-length lists, loops, and protocol state transitions — for the critical 5% of a Python codebase where one bug costs money or corrupts state.

- **Anthropic’s AnTT proof kernel, zero holes, zero added axioms** — standalone `.antt` certificates and SHA-256 receipts replayed with `--z3 off` (with `--regenerate` for statement checks), no JVM, and zero mandatory runtime dependencies. `Protocol` method contracts are explicit quantified hypotheses checked for realizability and listed in `protocol_laws`.
- **Readable counterexample witnesses straight from AnTT (`omega` / `grind`)** — decoded back into Python parameter names, `Decimal`s, dates and failed obligations even with `--z3 off`.
- **Anti-cheating contract audits (`pyrattle audit`)** — catches weak specifications (written by humans or coding agents) that still pass when a price changes or a side-effect like `notify()` is deleted.
- **Differential fuzzing against CPython** — [tests/test_differential_wp_fuzz.py](tests/test_differential_wp_fuzz.py) compares AnTT’s own `normal_form` evaluation and WP verdicts directly against CPython across arithmetic, `Decimal`, collections and `try`/`except`.

It works with standard typed Python (`dataclass`, `Enum`, `Decimal`, `datetime`, `Protocol`) or optional Pydantic, pairs strict `ty` and `Ruff` with machine-checked AnTT proofs, and runs natively on **macOS (Apple Silicon) and Linux** (no Bazel or Linux VM required on macOS).

## Can a webhook fire before commit?

Save this as `checkout.py`. The adapter exposes one integer, `tx_open`, as a model of its transaction state.

```python
from typing import Annotated, Protocol
from pydantic import BaseModel, ConfigDict, Field
from pyrattle_verify import ensures, requires, verified

class Order(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    amount: Annotated[int, Field(gt=0)]

class Receipt(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    amount: int = Field(gt=0)

class Port(Protocol):
    tx_open: int

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self: self.tx_open == 0)
    def commit(self) -> None: ...

    @requires(lambda self, amount: self.tx_open == 0 and amount > 0)
    @ensures(lambda self: self.tx_open == 0)
    def notify(self, amount: int) -> None: ...

@verified
@requires(lambda db: db.tx_open == 1)
@ensures(lambda db, order, result: db.tx_open == 0 and result.amount == order.amount)
def settle(db: Port, order: Order) -> Receipt:
    db.commit()
    db.notify(order.amount)
    return Receipt(amount=order.amount)
```

The CLI reads the module without importing it. For every valid order and initially open transaction, AnTT checks that the client meets both method preconditions, leaves the transaction closed and returns a positive receipt for exactly the order amount. **Delete `db.commit()`** and the proof fails at the notification boundary — even with `--z3 off`, AnTT reports `unknown` (`wp_obligation`) with the decoded failing obligation and abstract witness:

```text
checkout.py UNKNOWN
  checkout.py:26:1 [wp_obligation] settle failed obligation `db.tx_open == 0` (AnTT grind)
    antt witness (abstract): order.amount = 1
```

This is a conditional guarantee. The integer is *ghost state*, an observable projection supplied by the adapter. The proof assumes that it reflects the database and that each method honors its contract on normal return. **Zero holes and zero added axioms** describe the checked proof. The adapter contracts remain explicit hypotheses. See the [full settlement example](examples/framework_boundaries.py) and [trust boundary](docs/threat-model.md#protocol-adapters).

## Try it

### Give your coding agent one request

> Read the [PyRattle skill](.agents/skills/pyrattle/SKILL.md). Check the toolchain, generate a checkout demo, verify it and replay its certificate. Remove `db.commit()` in a copy and show the failing obligation. Audit the original and explain which effect its contract leaves optional.

With the verification tools installed and the environment active, run

```sh
pyrattle doctor --strict
pyrattle demo --out my-check
pyrattle check my-check/checkout.py --wp-only --no-cache --emit checkout.antt
pyrattle replay checkout.antt --json
python my-check/test_checkout.py
pyrattle audit my-check/checkout.py --json
```

The demo uses frozen dataclasses and the standard library test runner. It prints a command to break a temporary copy. The original passes verification, but the audit intentionally exits 1. The contract requires a closed transaction and the right receipt, yet permits dropping `notify`. See [how to specify a call count](examples/framework_boundaries.py). Use `--force` only to replace the three generated files.

### Carry a proof receipt

Keep the JSON receipt with your trusted build records. Use new output paths for each run.

```sh
pyrattle check my-check/checkout.py --wp-only --emit verified.antt --manifest receipt.json
pyrattle replay --manifest receipt.json --source my-check/checkout.py --json
```

Replay compares the exact bytes of the certificate, source and imported siblings, checks the declaration count and runs AnTT without the cache. For artifact-only review, omit `--source`. If no source is found, the report says `source_checked: false`. The [receipt format](docs/ir-rules.md#proof-receipts) uses relative names and SHA-256 digests. Anyone able to replace both files can make a new receipt. Keep a trusted copy.

### Install the tools

With both wheels from the same build in `dist/`, run this from the checkout. Use the AnTT wheel for your platform. The command uses local artifacts and assumes no PyPI release.

```sh
uvx --python 3.14 --from ./dist/pyrattle_verify-0.1.9-py3-none-any.whl --with ./dist/pyrattle_antt-*.whl --with ty --with ruff --with pydantic pyrattle check examples/framework_boundaries.py --wp-only --json --z3 off
```

For a source checkout, install Git, a C linker, rustup and uv. The setup script fetches the pinned upstream sources, builds the PyO3 extension and installs the libraries under `.toolchain/`. Allow several GB of temporary build space.

```sh
uv sync --locked --python 3.14
rustup toolchain install 1.97.1 --profile minimal
./scripts/setup-antt.sh
uv run --no-sync pyrattle check examples/framework_boundaries.py --wp-only --json --z3 off
uv run --no-sync pyrattle check --wp-only --json --z3 off
uv build --wheel
```

To try the example above, replace the example path with `checkout.py`. See [wheel installation and replay](docs/wheel-check.md) for an isolated environment.

### Choose the boundary

| When | What runs |
|---|---|
| Before startup | `pyrattle check` runs strict ty, isolated Ruff, Python lowering and AnTT. The default mode retains additional path proofs and source comparisons where available. |
| While editing | `--wp-only` sends the program directly to the weakest-precondition (WP) checker. Read `diagnostics` and `wp_checked` in the JSON report. |
| At import | Outermost `@verified` triggers module verification and enforces the supported runtime boundary. Deploy the verification tools if you keep it. |
| At call time | Plain `@requires` and `@ensures` check concrete values and raise `ContractError`. A CI-only setup can ship these predicates without the proof toolchain. Preserve any type, validation and alias assumptions at the application boundary. |

For deployment without the package, use the [optional import example](examples/optional_dependency.py) and verify the exact source in CI. Its fallback disables **all** runtime checks. Enforce inputs, state and alias assumptions at the application boundary. See the [allowed guard](docs/threat-model.md#optional-runtime-dependency).

For project checks, select the code you intend to verify. This repository lists its 51 acceptance modules in [pyproject.toml](pyproject.toml). In your own project, use a selection such as

```toml
[tool.pyrattle]
include = ["app/rules/**/*.py"]
strict = true
wp_only = false
cache = false
verify_on_import = true
```

For local iteration, `pyrattle check --cache --wp-only --json` reuses successful reports for unchanged inputs. Check `cached` for each module. Use `--no-cache` in CI for fresh verification. Emitting a proof and auditing contracts always bypass the disk cache. See the [cache and import policy](docs/threat-model.md#local-report-cache).

Review the selected files and `ir_unchecked`. An unsupported function must fail the strict gate. A successful proof can still satisfy a weak specification. Run `uv run pyrattle audit examples/pricing.py --json --z3 off` to see a changed price that the contract permits. This example intentionally exits with code 1. [How to read an audit](docs/contract-audit.md)

## Supported Python, 0.1.0–0.1.9

The checker accepts a closed subset. The examples below show which operations compose in each fragment.

| Area | What the checker covers | Example |
|---|---|---|
| Functions | Preconditions, postconditions, assertions, checked calls, branching, nested loops, invariants and decreasing ranks for total recursion | [Recursion](examples/recursion.py) |
| Boolean contracts | Nested `and` and `or`, tuple membership, loop invariants and exact transition relations over projected fields | [Order transitions](examples/enums_fsm.py) |
| Modular proofs | Direct calls to verified helpers, including nested calls, one-hop sibling imports and protocol clients | [Discounted order](examples/protocol_models.py) |
| Arithmetic | Exact integers, positive-divisor `//` and `%`, `min`, `max`, `abs`, `int \| None` and explicit absence checks | [Division](examples/arithmetic_divmod.py) |
| Lists | Arbitrary lengths, aliases, negative indices, writes, append, pop, snapshots, `all`, `any` and `sum` | [Aggregates](examples/builtins_aggregates.py) |
| Validation | `Annotated` bounds, Pydantic fields and after-validators, frozen `@dataclass` guards, constructor obligations | [Standard library records](examples/dataclasses_stdlib.py) |
| Type models | Fixed-scale `Decimal`, `date`, UTC `datetime`, `timedelta`, enums including `StrEnum`, `Literal`, Unicode `str` equality and length | [Time intervals](examples/temporal.py) |
| Adapters | `Protocol` ghost state, method contracts with Layer 2 arguments and results, order of effects | [Typed ports](examples/protocol_models.py) |
| Cleanup | Explicit local exceptions, typed `try/except`, contracted `with`, commit on return and rollback on a modeled raise | [Both exits](examples/exceptions_context.py) |
| Records | Two flat integer-record variants, `isinstance`, class patterns, nested construction | [Ok or Err](examples/unions_nested.py) |
| Binary values | Exact bytes, length bounds, equality, literal prefixes and protocol handoff | [Binary receipts](examples/binary_receipts.py) |
| Record lists | Per-row predicates, weighted sums, checked append and indexed replacement over arbitrary lengths | [Line items](examples/record_lists.py) |
| Keyed state | `set` membership, updates and subset contracts, integer-valued `dict` with symbolic integer or string keys, guarded lookup and defaults | [Graph edges](examples/sets_dicts_graphs.py) |
| Transaction audits | Drop or reorder calls inside branches, typed handlers and context managers. Review `survived` edits and `incomplete_reasons` separately. | [Ledger](examples/transaction_model.py) |
| Tooling | JSON reports, strict selection, optional Z3 witnesses, contract mutation audits, opt-in `.pyrattle_cache/` | [Audit outcomes](docs/contract-audit.md) |

Set `PYRATTLE_VERIFY_ON_IMPORT=0` to skip the import-time proof after verifying the same sources in CI. The runtime boundary still checks values and contracts. Audit reports distinguish `detected` failures, `wp_rejected` proof failures, `survived` edits and `inconclusive` attempts.

### What does a caller actually know?

In [`submit_discounted`](examples/protocol_models.py), the caller proves that the bonus is within bounds before calling `compute_payable(amount, bonus)`. The helper guarantees `result == amount - bonus`. That equality and the caller's strict inequality establish the positive amount required by the port. Weaken the helper's contract to nonnegativity and the helper still verifies, but the caller cannot rule out zero. [Regression tests](tests/test_disjunction_composition_wp.py) check that AnTT rejects the caller in this case.

The [state machine](examples/enums_fsm.py) has two guarantees. Tuple membership or a chain of equalities restricts the possible states. A disjunction of input/output pairs also rules out a transition to the wrong *allowed* state. The checker supports both forms in projected contracts. See the [proof rules and limits](docs/ir-rules.md#boolean-contracts-and-direct-calls).

### Standard Python types

[Order transitions](examples/enums_fsm.py) use `StrEnum`, `Literal` and `match`. [Booking windows](examples/temporal.py) check calendar bounds, UTC timestamps and the order of interval endpoints. [Money](examples/money_decimal.py) uses `Annotated[Decimal, Field(decimal_places=2)]`. When splitting a bill, the checker proves that all shares plus the remainder account for every cent.

[Frozen dataclasses](examples/dataclasses_stdlib.py) can use standard-library types alone. PyRattle checks the guards in `__post_init__` at construction and uses them as premises on entry. [Ownership checks](examples/strings_ownership.py) compare exact strings and count Unicode code points. The [built-in function examples](examples/builtins_aggregates.py) cover `min`, `max`, `abs`, an indexed witness for `any` and the effect of appending an element on `sum`.

The [typed protocol example](examples/protocol_models.py) passes an order, a decimal amount, a UTC timestamp and a positive priority to an adapter. Its client proof checks the method preconditions and derives the receipt guarantees from the declared method contract.

The [type models](docs/capabilities.md#standard-python-type-models) project these values into integers. The trusted Python frontend checks units and emits domain obligations. AnTT checks the resulting IR. Use `@verified` to enforce the same input domain at runtime.

## Rattle and PyRattle

In short: PyRattle embeds the **full AnTT proof kernel** in Python and covers the core constructs needed for critical business logic (loops, recursion, `Decimal`, `Enum`, `datetime`, `dataclass`/Pydantic, `Protocol`, `with`/`try/except`, collections, strings, bytes, and reproducible proof receipts). It is **not** a port of Rust’s borrow checker, low-level memory guarantees, or `async`/concurrency, and it still trusts CPython and the Python-to-IR translation.

### 1. Shared proof concepts

Both systems use AnTT. Each proves statements about its own intermediate representation. The rows describe corresponding proof obligations. No equivalence theorem connects the two languages.

| Property | Rattle | PyRattle |
|---|---|---|
| Contracts and invariants | MIR obligations at calls and returns, representation invariants | [Preconditions and postconditions](examples/balance.py), [field bounds and model constructors](examples/pydantic_models.py) |
| Progress | Loop invariants and decreasing measures | [Inductive loops](examples/nested.py) and [total direct recursion](examples/recursion.py) over a natural rank |
| Sequences and aliases | Ownership, borrowing and sequence models | [Arbitrary-length integer lists](examples/quantifiers.py), heap updates through aliases, checked indices and quantified `all(...)` |
| Arithmetic and absence | Typed integers and options | Mathematical integers, [floor division and remainder](examples/arithmetic_divmod.py) with a proved positive divisor, `int \| None` |
| State transitions | Ghost fields and contracts on effects | [Protocol clients](examples/framework_boundaries.py) proved under explicit adapter assumptions |

### 2. Where Python needs help

| Gap | What PyRattle checks |
|---|---|
| Dynamic types and unchecked escapes | Strict ty plus a closed AST reject unsupported annotations, `Any`, casts and dynamic dispatch outside the modeled subset. |
| Hidden effects | Ruff and frontend checks reject mutable defaults, `exec`, `eval`, global or nonlocal writes, star imports and bare exception handlers. |
| Coercion, aliasing and rebinding | Strict Pydantic validation supplies schema assumptions. `@verified` checks exact supported types, rejects [shared mutable arguments](examples/safety_shield.py) such as `f(x, x)` and pins checked callees. |
| Vacuous or weak contracts | The checker screens for `contradictory_requires`. Mutation audits look for behavior changes that survive the specification. Optional Z3 helps find witnesses. Only AnTT can accept a proof. |

### 3. Where Rattle goes further

Rattle has a [verified optimizing backend](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md) targeting a model of x86-64 and Linux. Its scope includes O3 compilation, Polonius-style borrowing, unsafe code, raw pointers, SIMD, floating point, async operations and locks. PyRattle trusts CPython and the Python AST-to-IR translation. It makes no machine-code guarantee. [Threat model](docs/threat-model.md)

The [parity matrix](docs/parity.md) covers 21 scenarios. The Rattle reference machine and CPython agreed on 1,265 observations across 18 of them. Three vector cases have separate Python checks. The comparison did **not** run the upstream verifier through Bazel. [Raw results](docs/parity.json)

### 4. Where Python is convenient

Developers and agents write ordinary typed Python. Keep request handlers, database sessions, HTTP clients and workflows in adapters. Verify the decisions and call order against [small typed interfaces](skills/pyrattle/references/frameworks.md). No framework dependency is required by the core. The proof covers the modeled cleanup calls. Framework internals, retry policies and the physical effects of rollback remain adapter responsibilities.

## Platforms and size

| Target | Evidence |
|---|---|
| macOS arm64 | Native CPython 3.14 verification and isolated wheel smoke tested locally. |
| Linux x86-64 | An earlier wheel passed a smaller suite under QEMU. The [CI workflow](.github/workflows/ci.yml) targets a hosted x86-64 runner for the full suite. |
| Linux arm64 | Native CI target. A passing run on that architecture is required before claiming validation. |

The `pyrattle-verify` wheel is about **268 KB** with **zero mandatory Python dependencies**. On macOS arm64 the compressed downloads for `pyrattle-antt`, ty and Ruff total about **49 MB** for AnTT binding 0.1.0, ty 1.5.0 and Ruff 0.17.8. These figures exclude Python, optional Pydantic and Z3, and source-build tools. Installed sizes differ.

The [upstream Rattle build guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#bootstrapping) specifies x86-64 Linux and Bazel and reports a four-to-six-hour compiler bootstrap on 12 cores with 32 GiB of RAM. PyRattle loads AnTT in process. It does not bootstrap the Rattle compiler.

## Reproduce the proofs

The acceptance gate checks **141 of 141 functions in 51 modules** in both default and direct WP modes. It checks 44 return expressions independently against the original Python AST, replays each module, then builds a standalone WP artifact with **637 declarations**, one shared `Code` family and one `sound` theorem. The [kernel acceptance policy](src/pyrattle_verify/backend.py) requires fresh checks, zero holes and zero added axioms. Replay uses the same AnTT kernel implementation.

```sh
out=$(mktemp -d)
PYTHONHASHSEED=11 PYRATTLE_WP_BUNDLE="$out/wp-all.antt" ./scripts/check-certificates.sh
PYTHONHASHSEED=73 PYRATTLE_WP_BUNDLE="$out/repeat.antt" ./scripts/check-certificates.sh
cmp "$out/wp-all.antt" "$out/repeat.antt"
uv run --no-sync pyrattle replay "$out/wp-all.antt" --json
uv run --no-sync python -m scripts.rattle_port.parity --check
```

`replay` checks the goals present in the file with a fresh kernel and reports its SHA-256. Compare the digest and declaration count with a trusted build to detect replacement or truncation. A valid proof alone cannot identify the Python source it came from.

The counts measure this [example suite](examples/README.md). See [IR rules](docs/ir-rules.md), [Python semantics](docs/python-semantics.md), [additional path proofs](docs/ir-certificates.md) and the [roadmap](ROADMAP.md) for what each check establishes.

## License

[Apache-2.0](LICENSE). PyRattle is an independent research project. The [notice](NOTICE) identifies the pinned Anthropic Rattle and AnTT sources and modifications.
