# Reading failures

Read `status` and `diagnostics` together. In a project report inspect `reports` per file. Diagnostics can include `path`, `function`, `line`, `column`, `kind`, `message`, `hint` and `counterexample`. A location may be null. A tool rule ID can be the kind. Use the module’s `stage` and `reason` for context.

| Kind or status | First action |
|---|---|
| `configuration` | Correct the include patterns and booleans in the scan root’s `[tool.pyrattle]`. Check that the intended module was selected. |
| ty diagnostic ID | Fix the annotated domain or the predicate expression at the reported location. Avoid `Any`, casts and suppressions. |
| `B006`, `PGH003` | Remove the mutable default or type suppression and express the supported parameter type explicitly. |
| `S102`, `S307`, `unsafe_binding`, `PLW0602`, `PLW0603`, `F403`, `F405` | Replace dynamic execution, hidden globals and indirect bindings with named imports, explicit inputs and direct calls. |
| `E722`, `S110` | Catch a declared local exception and implement cleanup. Keep unexpected I/O failures in the adapter. |
| `unsupported` | Isolate the first unsupported statement or annotation. Verify the extracted rule and record the boundary. |
| `contradictory_requires` / `inconsistent` | Construct one valid input satisfying all fields and predicates together. Reconcile the conflicting domain bounds with the intended specification. |
| `disproven` | Replay `counterexample.inputs` in a regression test and repair the branch that produces the wrong result. |
| `wp_obligation` | Find the first missing fact at the operation. Check bounds, division, narrowing, method preconditions, loop preservation and descent before the final postcondition. |
| `unknown` | Inspect the failed declaration or missing tool. If the failing state is abstract, strengthen the invariant or callee guarantee with a separately justified fact. |
| `one-way-decision` | Decide whether valid inputs must also be accepted. Express both directions when required. |
| `impossible-acceptance` | Work through a valid approval and reconcile the conditions that exclude it. |
| `wp_rejected` | A mutation failed a specific WP goal. Inspect `failed_goal` and `failure` if the rejection was unexpected. |
| `survived` | A symbolic or effect edit still verifies. Check equivalence and require the intended result, state or order. |
| `weak_spec` | Compare the audit witness’s `original` and `mutant` outcomes. Add the missing intended relation and rerun the mutation. |
| `audit_incomplete` / `incomplete` | Read `incomplete_reasons` for unresolved edits, proof controls, missing candidates or truncation. Increase `--max-mutants` only for truncation. |
| `unsound` | Stop relying on the verdict. Preserve the accepted invalid control with its exact checker revision for investigation. |

For `check`, exit 1 indicates a counterexample or inconsistency. Exit 2 includes unsupported input and inconclusive checks. For `audit`, exit 0 means `no_findings` over the generated edits, 1 indicates a finding or failed control, and 2 includes incomplete runs. Review [audit semantics](../../../../docs/contract-audit.md) before using these as CI policy. Never fabricate a concrete witness from a failed tactic.

## Diagnosing control and data proofs

| Symptom | First check |
|---|---|
| `wp_obligation` on cleanup | Trace the nearest matching handler. Check both the closing state and the effect of each hook against the entry snapshot. |
| Failure on an `Err` arm | Handle that tag explicitly and match its own constructor guards. A proof for the success payload cannot discharge the error case. |
| Nested constructor fails | Check the child invariant against the exact expression passed to the constructor. |
| Missing lookup or removal proof | Establish membership before the first read or removal on each path, including inside a precondition. |
| No finite map witness | Supply a small concrete legal input to investigate contradictions. A bounded search can be inconclusive. |
| Runtime boundary error | Check exact key, value and variant classes, distinct mutable roots, state-neutral factory creation and exception propagation. |

Treat `detected` as a concrete audit finding about the mutant and `wp_rejected` as rejection of a proof goal. Inspect `survived` changes for missing guarantees. An `inconclusive` result needs further investigation.
