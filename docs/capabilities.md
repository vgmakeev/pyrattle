# What PyRattle can reuse

Studied against [anthropics/rattle at 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). AnTT and Rattle are research previews. The two layers solve different problems.

| Capability | Upstream implementation | Decision for PyRattle |
|---|---|---|
| Calls and returns | [Rattle contracts](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#contracts) make the caller establish each precondition. The callee establishes each postcondition on return. | Check each call precondition and each return. The caller quantifies over results satisfying the postconditions. Direct self calls require strict descent. Mutual recursion is rejected. |
| Progress and exceptions | Rattle separates conditional postconditions, panic freedom and totality. | Use exact integers, modeled collection updates, contract calls, direct recursion and terminating while loops. Prove list bounds and key membership. Route explicit local raises to typed handlers and check cleanup against Protocol hooks. Reject operations with unmodeled domain errors. Ignore exhaustion of resources, tracing and interpreter failure. |
| Models, mutable borrows and ghost fields | Rattle relates representations to mathematical values, and can name states before and after an exclusive borrow. | Flatten supported dataclass and Pydantic fields into immutable symbolic inputs. Track [list and dictionary identity, snapshots and writes](python-semantics.md) separately on each path. Compose [collection changes across checked calls](python-semantics.md#effects-across-calls) using inferred frames and declared postconditions. An adapter can expose [integer ghost state](ir-rules.md#protocol-clients) with explicit transition contracts. General heap objects remain outside the model. |
| Loops and recursion | [Derivations](https://github.com/anthropics/rattle/blob/main/rattle/compiler/proving/derivation/README.md) produce obligations for initiation, preservation and decrease. | Inductive while proofs with invariant and decreases markers. A terminal range over a nonnegative input reuses while induction. Fixed for loops expand up to 16 iterations with break, continue and loop else. Direct recursive calls use a decreasing integer measure and natural induction. [Quantified list contracts](ir-rules.md#quantification-over-lists) cover whole lists and loop ranges. |
| Proof generation | Rattle constructs goals from typed MIR and uses automated tactics or separately supplied proofs. | The trusted frontend lowers Python AST into IR. AnTT checks WP proofs over the emitted programs and additional path proofs where supported. It has no built-in Python semantics. |
| Logic | [AnTT](https://github.com/anthropics/rattle/tree/main/antt) supports dependent types, structural induction, records, equality, rewriting, search and arithmetic. | Start with closed, generated statements. Keep the proof target separate from the tactic. |
| Signed integers | [native.Int](https://github.com/anthropics/rattle/blob/main/antt/lib/native/src/Int.antt) gives signed differences of native naturals. The linear rules let omega reason over them. | Use ℤ and omega linear. Native ℕ would silently truncate negative subtraction. Use [floor division and remainder](ir-rules.md#positive-divisors) with proved positive divisors. [Euclidean division](https://github.com/anthropics/rattle/blob/main/antt/lib/native/src/Int/Examples.antt) gives −3 for 7 / −2, while Python gives −4. |
| Memory, effects and backend | Rattle's program logic also deals with memory, I/O traces, cancellation and locks. Its verified backends connect MIR to a model of x86/Linux. | Out of scope for the Python source checker. Neither CPython nor database transactions are verified. |

## Type checking

PyRattle uses the [ty CLI](https://docs.astral.sh/ty/reference/cli/) with all rules enabled as errors. It reads SARIF diagnostics for the module and its separately typed contract expressions. A successful type check is a prerequisite for verification. It never replaces checking the exact AST subset or discharging AnTT goals. The strict configuration applies only to checked modules and PyRattle's own development checkout.

## How to read the result

- Optional Z3 can find counterexamples and detect contradictory assumptions. An UNSAT response alone cannot count as an AnTT proof. The two tools consume the same mathematical goals, so a frontend bug can affect both.
- AnTT distinguishes unfinished goals, errors and resource limits. Require a successful whole check, no holes and no additional axioms. An omitted goal is invisible to the kernel. Reject unsupported Python before invoking either backend.
- [The AnTT verdict](https://github.com/anthropics/rattle/blob/main/antt/docs/what-accepted-says.md) normally trusts cached judgments, the elaborator and native extensions. Use a fresh cache or disable it. [antt-core](https://github.com/anthropics/rattle/blob/main/antt/docs/core-checker.md) can recheck an artifact with a second kernel. It shares assumptions and does not check the Python translation.
- [Rattle's trust model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md) also trusts its frontend. A proof about a mistranslated program remains a proof about the wrong program.

## Local probes

On macOS arm64 with Python 3.14 and Rust 1.97.1, the main AnTT kernel accepted signed withdrawal and subtraction/addition round-trip obligations. It rejected both an off-by-one withdrawal and a proof with a hole. The second kernel in antt-core reports that it runs only on Linux. PyRattle does not claim a second check.

[The Rattle compiler](https://github.com/anthropics/rattle/tree/main/rattle#limitations) targets x86-64 Linux. [Calling into Rattle from foreign code](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md#what-is-missing) currently requires an unproved build. PyRattle calls AnTT through its Rust library via PyO3 during verification. The checked functions execute in Python. The [parity harness](parity.md) compares a pinned set of programs with the Rattle reference machine.

## What remains to approach Rattle

The following are design targets, not current guarantees.

1. **Typed intermediate representation.** The solver-independent expression tree now feeds AnTT, optional Z3 and concrete witness replay. Add explicit sorts and Python source spans to all nodes. Test operators against CPython on signed inputs. Prove each lowering rule against a small interpreter defined in AnTT. The kernel checks WP composition over the emitted IR. The Python frontend still selects operations and contracts, with independent checks for a subset of translations.
2. **Data models.** Extend the existing record sums to heterogeneous payloads, relations across multiple lists, general options and tuples. Encode exhaustiveness, constructor invariants, lengths and indexing obligations. Extend quantified properties of arbitrary-length lists to relations between old and new values at each index. Mutable references require explicit alias and write permissions.
3. **Proof authoring.** Stable goal identifiers, separate AnTT lemmas and proof files, checked proof dependencies and no silent axioms. Extend direct recursion to mutually recursive functions with a shared measure. Keep mathematical termination separate from CPython stack limits.
4. **Effects and exceptions.** Extend explicit local raises and checked cleanup to exceptional adapter returns. Require contracts for external operations and surface unverified assumptions. An I/O trace can describe allowed calls, but a trace alone cannot establish that a remote service follows its specification.
5. **Concurrency.** Model atomic transitions, interleavings, lock order and cancellation for a restricted API. Prove the correspondence to the actual runtime separately. Arbitrary CPython callbacks, native extensions and scheduling are outside this boundary.
6. **Execution guarantees.** Rattle connects its MIR to a machine model with a verified backend. Equivalent guarantees for Python would require verified execution of the supported subset or a different trusted base covering CPython and its dependencies. The AST alone cannot establish them.

## Standard Python type models

The [projection registry](../src/pyrattle_verify/models/) translates a private AST after type checking. It records units and domains before erasing types. Input bounds become hypotheses. Constructor fields, arithmetic range checks and result bounds become proof obligations. The same domains guard exact Python values at the `@verified` boundary. This translation belongs to the trusted frontend. The [AnTT core](../src/pyrattle_verify/wp_checker.py) only sees its existing primitives.

| Domain | Representation and supported operations |
|---|---|
| [Enum, IntEnum, StrEnum and Literal](../examples/enums_fsm.py) | Distinct literal members map in declaration order to tags from zero through K − 1. Use equality, inequality and value patterns. Integer enum values need not equal the tags. Literal strings or integers must form a homogeneous, ordered domain. Aliases, custom enum behavior and comparisons across domains are rejected. |
| [Dates and durations](../examples/temporal.py) | A date uses its ordinal. UTC datetimes use signed microseconds since 1970-01-01. Durations use signed microseconds, including negative sub-day values. Date arithmetic uses the normalized whole-day component. The checker verifies representable ranges before returning a result. Only the standard UTC singleton is accepted. |
| [Fixed Decimal](../examples/money_decimal.py) | Declare one scale per function with `Field(decimal_places=s)`, where 0 ≤ s ≤ 18. The absolute integer coefficient must be below 10¹⁸. Use string literals, addition, subtraction, multiplication by integers and comparisons. Direct Decimal floor division and remainder require nonnegative dividends and positive divisors. For a split in minor units use `int(amount * 100)` at scale 2, then integer DivMod. |

The projected fragment supports direct functions and frozen records. Use named imports and inline annotations. Keep division and symbolic products in straight-line scalar functions. State bounds on the product when the arithmetic tactic needs them. Fixed-point evaluation at the verified boundary uses a local decimal context with precision 60 and traps inexact arithmetic. The guard rejects nonfinite values, floats and excess fractional digits, including trailing zeroes. Pydantic's own decimal and datetime checks can accept a wider domain. The subscription example also rejects non-UTC timestamps in its after-validator. Clients calling ordinary undecorated functions must establish these conditions themselves.

## Standard library records and built-ins

- [Frozen dataclasses](../examples/dataclasses_stdlib.py) support `slots=True`, required fields, positional or named construction and simple `if comparison: raise ValueError(...)` guards. Use `Annotated[Decimal, 2]` to select two fractional places without Pydantic. The same fixed-point limits apply.
- [Exact strings](../examples/strings_ownership.py) support equality, inequality, literals and code point counts. Use `Annotated[str, Field(min_length=1)]` for a refined boundary. [Encoding and trust](ir-rules.md#frozen-dataclasses-and-strings) describe the integer projection.
- [Integer built-ins](../examples/builtins_aggregates.py) include binary `min` and `max` and unary `abs`. Use compatible units for fixed decimals and durations. Dates and UTC timestamps support ordering and extrema. Apply `abs` to their difference, since Python has no absolute value for an instant.
- [List aggregates](ir-rules.md#built-in-aggregates) handle a direct Boolean `any` decision over a whole list or a bounded prefix and integer `sum(items)` in code, invariants and postconditions. Filters, a custom start value and arbitrary iterators are outside this fragment.

## Composing verified helpers

[Optional imports](threat-model.md#optional-runtime-dependency) support CI verification without a runtime dependency. A missing package disables the runtime guards. [Mutation audits](contract-audit.md) handle typed return values, variant-specific witnesses and nested effect calls. Check incomplete reasons even when a finding takes precedence.

The 0.1.7 example suite checks 141 functions in 51 modules. The standalone WP bundle has 637 declarations. See the [reproduction commands](../README.md#reproduce-the-proofs).

- [Transition contracts](../examples/enums_fsm.py) combine comparisons with `and`, `or` and finite tuple membership. The same integer encoding works over projected scalar fields, fixed-scale decimals, UTC instants, dates and durations. Use equality for tags and text.
- [Protocol clients](../examples/protocol_models.py) can call typed helpers before invoking a method. Direct calls use the established postcondition and result bounds. Narrow input domains must be justified at each call.
- [Tests](../tests/test_disjunction_composition_wp.py) exercise same-module and one-hop imports, named record arguments, nested calls, sums, quantifiers and guarded arithmetic. Recursive helpers export their totality theorem to ordinary callers. Use simple positional arguments. Bind intermediate results explicitly when expressions depend on evaluation order. Arbitrary higher-order dispatch and unrestricted composition of distinct IR fragments remain outside the checked subset.

## Control and structured data

- [Typed cleanup](../examples/exceptions_context.py) verifies explicit local exceptions and contracted synchronous context managers. A counter distinguishes commit from rollback even though both leave the transaction closed.
- [Record sums](../examples/unions_nested.py) support a pair of integer-field dataclasses or Pydantic records, tag tests and class patterns. Nested records carry child invariants. [Record lists](../examples/record_lists.py) support a single list of flat integer records, per-row conjunctions, sums of products, and one constructor append or indexed replacement followed by an integer return. Bounds, model guards, aggregate changes and final invariants are proof obligations.
- [Binary values](../examples/binary_receipts.py) support literals, length, equality, inequality and single literal prefixes. The runtime accepts exact `bytes`, including in records and protocols.
- [Proof receipts](ir-rules.md#proof-receipts) support default and WP-only single-file emissions. The suite includes 44 independent return comparisons.
- [Keyed collections](../examples/sets_dicts_graphs.py) model `int` and `str` keys, exact sets and integer-valued dictionaries. A set removal or dictionary subscript needs membership evidence. Subset postconditions express preservation across insertion.
- [Fragment limits](python-semantics.md#direct-wp-fragments-in-013) describe the accepted shapes. Each uses direct WP and the shared AnTT kernel. An example for one fragment does not establish that all combinations are supported.

## Pydantic v2

The checker reads a restricted schema from Python AST. [Direct model programs](ir-rules.md#model-constructors) support cross-field guards, read-only lists, nullable integers and validated model results. A Pydantic parameter bound becomes an assumption at function entry and an obligation at each checked call. A return bound is a goal before it can be used by a caller. It is possible to write a checked module with no PyRattle imports. See [quantity](../examples/quantity.py) and [payment](../examples/payment.py).

The proof covers normal paths after successful validation. Pydantic is trusted to enforce the declared constraints. The [Pydantic model documentation](https://docs.pydantic.dev/latest/concepts/models/) explains why an existing instance can skip validation. The payment example enables revalidation and uses frozen records. The verifier does not model invalid JSON, exception recovery, HTTP transport, or the effects of arbitrary custom validators beyond the supported guards.

## Framework boundaries and proposals

In Rattle, [closure contracts](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md) constrain callers, including a framework invoking an application callback. [I/O clauses](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md#each-clause) express properties of system calls. [Foreign functions](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md#with-foreign-code) introduce explicit assumptions. A verified trace of a request does not establish the state of the remote service.

The [protocol examples](../examples/framework_boundaries.py) check client call order and ghost-state transitions under [adapter assumptions](threat-model.md#protocol-adapters). The implementation of the external service is trusted. A versioned adapter could describe entry conditions at dispatch, possible results, exceptions, changes to state, and transaction scope for a limited API. Require evidence for each condition. A field type alone cannot prove a request has positive quantity. Model a timeout as permitting a remote write unless a stronger contract rules it out. Flag unknown calls as unsupported and expose each unproved dependency and version in a conditional verdict. Tests against a real framework can detect drift but do not prove the adapter.

The [typed adapter example](../examples/protocol_models.py) combines projected state, positional arguments, strict scalar records and refined results. A method can return the record directly. Keep the database and provider assumptions separate. The checker accepts explicit contracts on one adapter per client. External services, transaction isolation and delivery guarantees remain outside the proof.
