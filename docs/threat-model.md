# PyRattle threat model

## What a successful check means

A proof describes a function in the [emitted Python IR](ir-rules.md).
For `wp_checked`, the main AnTT kernel checks that the program meets its
postcondition under the stated input assumptions. The WP includes the
safety and progress obligations of the operations actually encoded. An
`ir_checked` entry can also come from a whole-function path certificate.
Use the default whole-function gate, inspect the names and keep the emitted
artifact with the source that produced it. A path-only report can leave
functions uncovered.

A contract may be too weak. For example, proving that a price is nonnegative
allows an implementation which always returns zero. A passing test grid
can expose some translation errors but cannot establish equivalence on all
inputs. The independent source checks cover only the expressions and stack
transitions listed in the report. The [Rattle threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md)
describes different stages, including a machine model. PyRattle makes no
claim about generated machine code.

## Trusted components

| Component | What we rely on |
|---|---|
| Source and toolchain | The files, Python interpreter, packages, import paths, native binding and tools belong to the intended build and remain unchanged during verification and use. |
| ty | Checks the module and separately typed contract lambdas. The checker rejects ty directives and ignores type-ignore comments. Static types alone do not enforce input values. |
| Ruff | Every fresh check runs the [isolated Ruff gate](../src/pyrattle_verify/shield.py) with suppression comments disabled. A missing binary or unreadable verdict blocks success. The selected rules reject mutable defaults, exec/eval, globals, star imports, bare or silent exception handlers and blanket type ignores. Ruff uses E722 for bare except (formerly B001). AST checks also reject nonlocal, Any and cast. These checks target specific Python hazards and provide no general purity proof. |
| Python frontend | Parsing, name resolution, schema extraction, lowering, arithmetic and heap representations, effect analysis, domain checks, and encoding the intended premises and conclusions are trusted. A translation bug can lead to a proof of a different program. |
| AnTT | The main kernel, mounted libraries, native natural arithmetic, PyO3 bridge and report checks are trusted. The [acceptance gate](../src/pyrattle_verify/backend.py) requires every expected goal to be kernel checked, without holes, axioms or assumed dependencies. Optional Z3 helps search for witnesses. It cannot certify a successful WP proof. |
| Pydantic and CPython | We assume normal execution of the checked source, standard builtins and decorators, exact primitive types and Pydantic v2 validation consistent with the recognized schema. |

## Return comparisons and portable receipts

The suite independently encodes 44 return expressions from Python syntax, up from 17. AnTT checks definitional equality for these results, including typed field projections, integer division and binary predicates. Source selection, the interpretation of contracts and the correspondence of the two encodings to CPython remain trusted. The row model assumes exact schema instances in an ordinary list and no concurrent writes. The bytes projection models equality and literal headers only.

A [proof receipt](ir-rules.md#proof-receipts) is an unsigned build record. Keep its provenance separate from the artifact. Replay hashes the same bytes it checks and validates the declaration count. By default it does not regenerate IR, rerun the frontend or authenticate the coverage claims (`statement_checked: false`). Check `source_bytes_checked` (`source_checked`) and supply `--source` to require the exact source and direct sibling set, or pass `--regenerate` to re-emit the certificate from the source and verify statement equality (`statement_checked: true`). Without source, a successful replay covers the certificate alone.

## Optional runtime dependency

A library can [verify a module in CI](../examples/optional_dependency.py) without installing PyRattle in the deployed process. Keep the guard in the import section.

```python
try:
    from pyrattle_verify import ensures, requires, verified
except ImportError:

    def verified[T](fn: T) -> T:
        return fn

    def requires(predicate: object):
        return lambda fn: fn

    ensures = requires


@verified
@requires(lambda count: count > 0)
@ensures(lambda count, result: result == count - 1)
def consume_one(count: int) -> int:
    return count - 1
```

The [guard parser](../src/pyrattle_verify/optional_imports.py) permits only named, unaliased imports from `pyrattle_verify` and one handler for `ImportError`, `ModuleNotFoundError` or their pair. No exception binding, `else` or `finally` is allowed. The handler can define only imported names. It accepts identity decorators, decorator factories (`requires`, `ensures`, `context`), inert loop markers (`invariant`, `decreases`), an empty `Ghost` marker and compatible aliases. Define every name the module uses. Put no initialization or other imports in the handler.

PyRattle checks the import branch. Internal ty sees that branch with original line numbers, Ruff scans the original file, and receipts and cache keys cover the entire source including the fallback. Check the original file with standalone ty as well. The kernel does not verify the fallback.

**If the import fails, no runtime predicates, type guards, adapter checks, Decimal context guards or import-time proofs run.** Import errors inside a broken installation can also activate the fallback. Verify the shipped revision in CI and independently enforce the theorem's input, alias, adapter, and exact `Decimal` context (`prec >= 18`, no silent rounding) assumptions. Ordinary Python still evaluates decorator arguments and arguments to no-op markers. With the package installed, `PYRATTLE_VERIFY_ON_IMPORT=0` skips import verification but retains call-time checks.

## Runtime boundary

The static CLI reads the source without importing it. Importing the module
executes ordinary Python. The outermost `@verified` decorator checks the
whole source at decoration time and caches successful analysis by source
text in this process. It uses the function's qualified name and first line
to find its signature. This assumes the loaded code matches that source.

The nearest enclosing `pyproject.toml` can set `[tool.pyrattle] verify_on_import = false`.
The default is true. An explicit `PYRATTLE_VERIFY_ON_IMPORT` value takes precedence.
Setting `PYRATTLE_VERIFY_ON_IMPORT=0` (or `off`/`false`) skips import-time
AnTT, ty and Ruff invocation while still parsing layouts via the pure-Python
frontend and enforcing the full runtime safety shield (exact types, disjoint
mutable arguments, strict model re-validation, `Protocol` adapter contracts,
and dependency pinning). Use this mode only when CI has already verified the
exact deployed source with `pyrattle check --no-cache`.

Each wrapper keeps its own expected references to reachable module functions,
model classes, supported builtins and markers. It compares identities at
entry, before calling application code. Replacing a helper, including a
transitive dependency, deleting it, or shadowing a referenced builtin raises
`VerificationError`. Self calls refer to the verified wrapper. Define other
callees before decorating an entry point so their identities are available.
The static CLI can order forward declarations independently.

The wrapper checks the declared primitive and container domains. It enforces
recognized Annotated bounds on entry and on normal return. Two mutable
parameters must never reference the same object. The outer wrapper checks
identity before any application mutation. This justifies separate heap cells
for exact lists, sets and dictionaries in the supported domains. Internal aliases still refer
to the same cell. Calling the unwrapped function bypasses this boundary.
Plain Python annotations alone enforce no runtime constraints.

For model
inputs it requires the exact class, builds a fresh field mapping and invokes
strict validation even for instances made with `model_construct`. Invalid
inputs may raise `TypeError`, `ValidationError` or `ContractError`. A valid
[model constructor](../examples/pydantic_models.py) must establish each
declared integer bound and recognized after-validator guard before returning.
That result relies on Pydantic implementing the declared schema. The
proof does not cover malformed external data, arbitrary validators or the
implementation of JSON parsing. A frozen model can still hold a mutable list.
Model list fields are read-only during a verified call.

## Local report cache

The [CLI cache](../src/pyrattle_verify/cache.py) is disabled by default. Enable
it with `--cache` or `cache = true` in `[tool.pyrattle]`. The CLI flag takes
precedence. The local `.pyrattle_cache/` directory stores successful JSON
reports. The SHA-256 key includes the exact UTF-8 source including line endings,
direct sibling sources and names, check flags, interpreter and tool versions,
the verifier sources, the native binding and mounted AnTT library contents.

A hit trusts the local filesystem and prior report. It skips ty, Ruff and
the kernel. A directory reports `cached: true` only if every selected module
was served from cache. Never accept a cache supplied by an untrusted checkout.
For fresh evidence use `--no-cache`. Emission, audit and import verification
bypass this disk cache. The certificate gate replays fresh proofs.

## Protocol adapters

A [Protocol client](ir-rules.md#protocol-clients) proves a conditional
statement. The adapter must satisfy every method contract on normal return
and must not hold aliases to or mutate caller collections (`list`, `dict`, `set`)
or records (an explicit frame assumption).
Those contracts are explicit quantified hypotheses of the AnTT theorem.
A clean kernel report rules out undeclared axioms and holes. It does not
establish that any particular implementation satisfies the hypotheses,
or that a set of adapter contracts is realizable. Review these assumptions
and exercise adapters against actual services separately.

At runtime, `@verified` wraps the supplied object for the duration of the
call. It reads the declared integer projection, saves per-method snapshots,
checks preconditions before dispatch, and checks results and postconditions
after return. The model assumes stable field reads, no concurrent writes
and accurate projections. A reported `tx_open == 0` has to agree with the
actual transaction state. An adapter that performs an unreported effect
can violate the intended policy. Detecting a bad return cannot undo a
debit or an HTTP request. The [cleanup example](../examples/exceptions_context.py) proves the
declared protocol transitions for explicit raises and normal exits.
The factory must preserve the projected state. The runtime wrapper checks
that condition and checks the actual enter and exit methods against the
specified hooks. It rejects exception suppression. The proof assumes that
these operations complete as specified. Unexpected adapter failures,
cancellation, retries and the database implementation of rollback remain
outside the proof.

The frontend selects typed handlers, projects nested fields and selects
the field order and weight of a record fold. These transformations are
trusted. Runtime checks require exact variant classes and recursively
validate the modeled fields. Distinct mutable input roots cannot alias.
Collection proofs assume ordinary built-in key equality and stable contents
apart from the modeled updates.

## Sibling modules

The [file resolver](../src/pyrattle_verify/linking.py) accepts named
one-hop relative imports from ordinary sibling files. It rechecks the
sibling source with ty and Ruff, then includes the selected definitions
and their dependencies from that same file in the caller proof. A named
schema import carries the field layout and the source of its class.
Use explicit type imports and avoid collisions between dependency names.
Audits pass the same sibling snapshot through the baseline and mutations.
With import verification disabled, loading the runtime layout skips tool
checks for siblings as well. CI must cover those exact files. At decoration time the runtime checks the supplied
function against the verified origin, name and source text. Later calls
use the same identity check as local helpers. The Python package loader,
file identities and correspondence between inspected source and running
code remain trusted.

## Exclusions

The frontend rejects global and nonlocal declarations, local or star imports,
dynamic execution, calls through function aliases or untyped parameters, and
custom model properties and attribute hooks. The supported validators only
raise a literal `ValueError` on a failed integer comparison and return self.
See [boundary tests](../tests/test_pydantic_boundary_wp.py).

This is a correctness checker for cooperative code. It supplies no isolation
from hostile Python or native code. In-place changes to code objects,
closures, class methods or validation internals can preserve object identity.
Patching during a call, stale bytecode, changes before decoration, import
hooks, tracing, bypassing wrappers, concurrent mutation, C extensions and
ctypes are outside the guarantee. Use a separate isolation boundary for
untrusted code. Mathematical termination assumes sufficient resources.
Memory limits, CPython stack limits, asynchronous exceptions and external
services are outside the model.
