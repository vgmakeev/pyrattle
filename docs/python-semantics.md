# Python subset and proof obligations

[Lowering](../src/pyrattle_verify/frontend.py) checks the syntax of the whole function, including unreachable statements. It projects supported Pydantic fields on a private copy of the AST. The resulting [instructions](../src/pyrattle_verify/python_ir.py) contain source locations and operator tags. No application AST nodes reach the [symbolic executor](../src/pyrattle_verify/symbolic.py). This is an internal representation for Python, distinct from upstream Rattle MIR.

The path limits and case splits below describe symbolic execution. For direct `--wp-only` verification, including arbitrary-length list induction and protocol calls, see the [AnTT program semantics](ir-rules.md#program-semantics).

## Direct WP fragments in 0.1.3

| Python construct | Checked meaning and limits |
|---|---|
| `raise Cancelled("reason")` | A plain local `Exception` subclass with a matching typed handler. Use integer outcomes and direct control flow. No dynamic payload inspection, rethrow, `finally` or catch-all. An `else` runs on normal fallthrough only. |
| `with db.transaction()` | A single nullary Protocol factory with declared hooks. Commit on normal exit or return, rollback on a modeled exception leaving the block. The return expression runs before exit. No suppression or `as` binding. |
| `Result = Ok \| Err` | One binary union in the signature, with flat integer fields. Return a variant directly or accept a union argument and narrow it with `isinstance` or a class pattern. |
| `order.shipping.code` | Required nested fields on records declared child first. Constructors and inputs carry the child guards. |
| `list[LineItem]` | Read-only indexed access, `sum(row.n for row in rows)` and direct field comparisons in quantifiers. One integer column per list. |
| `set[int]`, `set[str]` | Membership, add, discard, checked remove and subset guarantees. Entry snapshots preserve the initial membership function. |
| `dict[int, int]`, `dict[str, int]` | Symbolic key reads require membership. Pass a string key parameter to select symbolic string-key lookup. A defaulted `get` is total for a defined default. State updates retain other keys. Use integer arithmetic on values and equality on text keys. |

[Examples](../examples/sets_dicts_graphs.py) prove a local rank obligation for a new edge. Global acyclicity additionally requires that every existing edge obey the same strict ranking. Direct WP models these updates independently of the literal-key path frames below. It does not model iteration order, concurrent edits or custom collection methods.

## Execution state

Each path has an environment E, input bindings E₀ and facts F. Names map to mathematical integers, optional integers or collection identities. F initially contains the input bounds and preconditions. Emitting a goal G asks AnTT to check the universally quantified implication F ⇒ G. Only the original inputs appear in E₀. Rebinding a parameter cannot change the identity observed by the caller. Writes to a mutable argument are visible through that identity.

| Instruction | State change or obligation |
|---|---|
| Integer assignment | Evaluate the right side using E, then rebind the target. An initialized local `name: int = expression` uses the same assignment rule. Its annotation supplies no extra proof assumption. Integer `+=`, `-=` and `*=` use the previous value. Multiplication normally needs one literal. The [direct division fragment](ir-rules.md#positive-divisors) permits symbolic products for quotient and remainder identities. |
| Decision | Partition F by the comparison and its complement using the translated Rattle rules. Short-circuit `and`, `or`, `not` and chained comparisons preserve Python's evaluation order. Shared operands of chains are pure. |
| Pattern matching | A stable integer input supports signed integer literals and alternatives such as `case 1 \| 2`. An optional integer supports `case None`. Both support a wildcard and pure guards. The first successful pattern and guard select the body. Strict ty rejects non-exhaustive matches. Captures, class and sequence patterns, computed subjects and subjects assigned anywhere in the function are unsupported. |
| Assertion | Prove every conjunct under F before adding the assertions to F. |
| Checked call | Prove the callee's preconditions using F. Introduce fresh terms for the result and potentially changed cells, then assume the declared postconditions. Calls follow dependency order and cannot recurse. |
| While | Prove invariant entry. Replace assigned integers with fresh terms. Under the invariant and guard prove a nonnegative measure. On each back edge prove preservation and strict decrease. The exit assumes the invariant and the negated guard. |
| Return | Prove output bounds and postconditions over the returned value, input snapshots and caller-visible state. A conditional return `return a if p else b` lowers to a branch with two returns. Only the selected arm evaluates. Boolean returns split into true and false paths. |

## Counted iteration

For a terminal `for i in range(n)` followed by a return independent of the index, use an unchanged integer input and an explicit precondition such as `n >= 0`. The first statement must be `invariant(...)`. The remaining body consists of integer assignments to initialized locals, with no writes to the index. The frontend initializes i to zero, adds the bounds 0 ≤ i ≤ n to the invariant, increments i after each step and uses n − i as both remaining work and induction measure. The existing while rule then checks entry, preservation, termination and the exit contract without an unrolling limit. Python leaves the index unbound or at its last value after iteration, so the synthetic final index is never exposed. The translation to this rule remains trusted.

## Finite iteration

The frontend fully expands a `for` with one name as target. An unshadowed `range` accepts one to three signed literal integers. A tuple or list literal contains up to 16 scalar expressions. Fresh internal names hold all elements in source order before slicing and iteration. Later assignments to the same Python names cannot change those saved values. One slice with literal bounds and a nonzero step is supported. At most 16 selected iterations are accepted. A larger range causes rejection before proof generation, with no prefix accepted as a complete loop.

A list parameter with a fixed length specified by an equality in a precondition can supply up to 16 elements. The rule requires a stable input and conservatively excludes subscript writes and potentially mutating calls throughout the function. A local assignment can build a fresh list using one synchronous comprehension generator over any supported finite source. Its scalar element expression uses a private binding that does not leak. Filters and nested generators are excluded. State certificates replay local allocation with a distinct list identity.

An iteration assigns its element to the target and executes its body. Plain or conditional `continue` resumes with the next iteration. A `break` exits to the statement after the loop, skipping its `else`. Normal exhaustion, including an empty iterable, enters `else`. Jumps inside match cases, nested loops, arbitrary runtime-sized ranges and iteration over other named containers are outside this rule. The frontend caps expansion at fewer than 1,024 instruction visits excluding the initial element snapshots. Existing symbolic execution and certificate limits also apply.

AnTT checks the expanded IR. The expansion itself is trusted and tested against CPython. The [batch example](../examples/batches.py) proves the multiplier and signed price difference exactly. Its stock-count contract proves the range from zero to two. Differential tests additionally check which inputs stop the scan.

## Local list semantics

A list literal allocates a fresh identity holding a tuple of integer terms. Two allocations with identical elements remain distinct. Assigning a list name copies the reference. Rebinding a name changes only that binding. A write replaces the tuple for every name pointing to the same allocation in this path. Sibling paths keep their old tuples. Append adds one element. A zero-argument `pop()` requires a nonempty list and returns the previous final element. It shortens the tuple for every alias, while the entry snapshot remains intact. Length is the current tuple size on that path. Local lists and fixed-size inputs support [pop with a computed index](../examples/pop_index.py). The verifier proves the signed bounds and selects the original value and remaining list for each possible position. Later cells shift left. A list of unknown length supports tail removal, including consecutive pops. The checker reserves a suffix for removals and considers short lists separately. A reachable pop on an empty list fails its nonempty obligation. In a resizing while loop, each tail pop has a nonempty obligation at the point of removal.

For each read or write with index i and size n, first emit both F ⇒ −n ≤ i and F ⇒ i < n. For a literal in range, use slot i when i ≥ 0 and slot n + i otherwise. For a symbolic index, continue once for each integer k in [−n, n) under the additional fact i = k. The slot is k modulo n. An empty list has no normal continuation. The two bound obligations still exist and cannot both hold on a reachable path.

This model expands small lists into scalar goals. Symbolic indexing rejects sizes above 128. A function may generate at most 256 obligations and visit at most 2,048 execution blocks. Repeated symbolic accesses can reach these limits much earlier. Unsupported cases stop verification. Lists store only integers. One fixed list may be updated through aliases introduced before a while loop. Dynamic reads in assignments and computed writes such as `items[i] += 1` select among the possible cells. Allocation and alias creation inside while remain unsupported. In function bodies indexed reads must be the entire assignment value or return expression. The checker rules out shadowed length calls and arbitrary methods.

### Changes of length inside while

[Length projection](../src/pyrattle_verify/length_loops.py) uses one nonnegative integer for a list that can only be observed through its length. A pure integer appended to the list increments the register. A standalone pop checks that the current length is positive, then decrements it. Each branch preserves the invariant and decreases the explicit termination measure. A separate binding keeps the entry length for `old_` contracts. Length and scalar counters can appear together in guarantees. The model assumes mathematical lengths and sufficient memory. The list identity must remain stable and the loop cannot call a checked function.

[Stack projection](../src/pyrattle_verify/stack_window.py) adds a finite suffix when a loop observes elements. Only negative literal indices are supported in this fragment. For each read, the index depth must fit the current length. Bounds for observations in the guard, invariant and measure become inductive facts. Bounds for return values and postconditions become separate exit goals. An assigned `pop()` captures the previous top before any slots move. Every alias observes the same updates. The previous state in `old_items` refers to entry values.

A static pass computes the deepest entry slot a step may read and the maximum temporary stack growth along its branches. Each push saves its operand before shifting the window. Each pop shifts in the opposite direction. Unused slots are padded with zero, and bounds prevent observing padding. When every path preserves or increases the length, the retained suffix suffices across arbitrarily many iterations. A variable-size argument currently supports one entry slot at the top. If a step can shrink the stack across iterations, the full initial size must be known and AnTT checks an upper bound at entry and on every back edge. The window including temporary growth is limited to 128 slots. Length-only loops have no such limit.

The effect report for a resized input says `possible_changes: ["length", "elements"]`. General callers cannot use this as a finite set of changed slots. A checked call that would need such a set is rejected.

## Input shapes and snapshots

[The value model](../src/pyrattle_verify/values.py) gives each mutable parameter a private root in the environment. Rebinding a local name leaves this root intact. Writes replace every alias in the current path, including the root. For a collection parameter `xs`, a postcondition receives `xs` from this root at return and `old_xs` from E₀. Callers must supply exact built-in containers with exact integer elements and string dictionary keys. The model excludes concurrent mutations and subclasses. Multiple inputs of the same mutable type require an outer `@verified` identity check and direct WP verification. Direct checked calls accept named collections and optional integers. These parameters remain outside Pydantic argument conversion.

### Lists of unspecified length

A literal length equality in the preconditions gives an exact shape. Without it, the model introduces a nonnegative symbolic length n. Let p be one more than the largest nonnegative literal index and q the largest magnitude of a negative literal index. A missing side has width zero. There is one path for each length below p + q, using that many actual slots. This preserves overlap, including the identity of slots 0 and −1 at length one. The remaining path assumes n ≥ p + q and stores only p prefix slots and q suffix slots. Its unobserved middle contributes n − p − q to the length. Appends extend the suffix. The allowed writes and appends cannot move a hidden element into a referenced slot.

The width p + q and a declared fixed length are each limited to 128. Actual variable lengths have no such bound. Symbolic indices and reads inside preconditions require a fixed shape. Counterexamples reconstruct concrete lists, filling unseen slots with zeros. The diagnostic renderer limits large synthetic collections to avoid unbounded allocation.

### Dictionaries and optional integers

For each referenced string key, an input dictionary has a presence bit in {0, 1} and an integer payload. The number of other entries is an independent nonnegative integer. Length sums all presence bits and this count. Writing sets the bit to one and updates the payload. A subscript read requires a proof that the bit is one. The two paths of `get` select the payload or the supplied integer default. Unmentioned keys in a counterexample are reconstructed with fresh strings.

An optional integer has its own presence bit. The payload is meaningful only on paths proving presence. Comparisons to None use `is` or `is not`. A postcondition of the form `guard or claim` with a presence or membership test proves the claim under the negated guard. A precondition reading a partial value must establish presence earlier in the same conjunction. For example, `"n" in d and d["n"] >= 0` is supported.

## Effects across calls

[Effect inference](../src/pyrattle_verify/effects.py) visits functions in dependency order. The caller tracks all dictionary keys and list positions that a callee can observe, including through transitive calls. Each normal return contributes a frame describing possible changes to the caller's objects. The analyzer compares immutable terms at the original object roots before and after the call. A parameter reassigned to a new local collection still has the same original root. An unmodified slot keeps its term. A new dictionary entry, a replaced slot and each appended element receive fresh values at the call site. Frames carry positions, keys and net append or removal counts. They contain no executable callee code.

At a checked call, the executor performs the following steps.

1. Bind arguments and prove every required condition using only facts available on entry. A length mismatch must be proved unreachable before the verifier can omit the continuation.
2. Select the frames matching the input shape. Small list lengths stay separate. A negative slot in a longer list is relative to its length before the call. Writes to original slots precede truncation or appending in the summary.
3. Apply each candidate frame to every alias of the argument in this path, including the caller's private root. A separate binding retains the callee's entry value for its `old_` references.
4. Instantiate the callee's proven postconditions on the new state and fresh return value. A guarded postcondition contributes its consequent only on the active arm. Standalone calls discard the result but retain the state change.

Multiple possible frames create separate paths. Their branch conditions may be hidden by the call boundary. An abstract selector marks the choice, so a failing obligation that depends on it yields `unknown`. An insufficiently constrained value can also produce `unknown`. AnTT still checks the obligations of every function in the module, including the callee.

The JSON `effects` object aggregates frames by function and parameter. `possible_removal_counts` appears when a list can shrink and records the possible net reductions in length. A pop followed by an append can instead produce a changed slot with unchanged length. `may_change_indices` covers existing list slots, `possible_append_counts` gives possible growth per invocation and `may_write_keys` lists dictionary entries. This is a conservative summary at return. It does not establish which writes happened during execution or model rollback. The inference algorithm and its translation to terms are trusted parts of the frontend.

[The WP checker](ir-rules.md#direct-recursion) supports direct self calls with an initial measure and [quantified list predicates](ir-rules.md#quantification-over-lists). The analysis rejects mutual recursion, calls that can mutate a collection inside a loop, and checked calls to a mutator that omits the changed parameter from every postcondition. The normal form requires named collection arguments. Boolean-returning calls are still limited to Pydantic boundary handoffs. [Call tests](../tests/test_call_effects.py) exercise nested updates, aliasing, guards, precondition failures and weak postconditions.

## Evidence and limits

[The tests](../tests/test_python_ir.py) evaluate path facts and results against CPython on fixed fixtures. They exercise negative indices, aliasing, rebinding, branch isolation and out-of-range witnesses. [State tests](../tests/test_input_state.py) replay structured counterexamples and check overlapping list positions, input rebinding, old values and guarded access. Only the test suite runs those fixtures. The CLI reads source without importing the application.

AnTT checks the generated goals. Correct translation from Python, the list model, normal interpreter behavior and the Pydantic boundary assumptions remain trusted. Differential tests can expose a mismatch but cannot establish equivalence for every program. A failing induction step or an unconstrained callee result can describe an unreachable state, so the verifier returns `unknown` for such abstract witnesses.
