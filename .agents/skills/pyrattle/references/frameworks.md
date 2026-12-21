# Proving a framework client

Keep framework imports, session acquisition and transport error recovery in the adapter. Put the business decision and a small `typing.Protocol` in the checked module. The [working examples](../../../../examples/framework_boundaries.py) use ordinary named imports. There is no `Ghost` class to instantiate.

## Database transactions and HTTP

Declare integer projections such as `tx_open`, `ledger` and `http_calls` before the method stubs. Attach `@requires` and `@ensures` to methods with ellipsis bodies. Give unchanged fields explicit frame conditions such as `self.ledger == old_self.ledger`. An omitted guarantee cannot be assumed by a caller.

| Operation | Required state | Promised state on return |
|---|---|---|
| Begin | Closed | Open, ledger and call count unchanged |
| Debit | Open, amount positive and funded | Still open, ledger reduced by amount, call count unchanged |
| Commit | Open | Closed, ledger and call count unchanged |
| Notify | Closed, positive amount | Still closed, ledger unchanged, one more HTTP call |

Use outermost `@verified` on the client for method checks around dispatch. The adapter must expose accurate projections, including any implicit ORM transactions. A postcondition failure cannot reverse an external effect. Exercise commit failures, timeouts, idempotency and retries separately. Mutation check — move notification before commit and require a WP failure.

## Checked cleanup

The [transaction example](../../../../examples/exceptions_context.py) uses `@context(enter="begin", commit="commit", rollback="rollback")` on a Protocol method returning `AbstractContextManager[None]`. Each named method needs its own precondition and postcondition, takes only `self` and returns `None`. Keep the factory free of effects.

Catch the local exception **outside** the `with` block to select rollback. Catching it inside and leaving normally selects commit. Specify what changes on success and what stays unchanged after rollback. Test normal completion, early return, a real raise and an incorrect exit hook. The runtime adapter observes the real enter and exit calls and rejects suppression. Failures raised by the adapter itself require separate handling.

## Request handlers and repositories

Validate the request with strict Pydantic fields. A repository returning `int | None` should state `result is None or result >= 0` when appropriate. Branch on `is None` before arithmetic, then build a named response model on every path. Verify the response constraints and any approval rule explicitly. Test invalid payloads and the actual route separately.

## Projected signatures

In [the order example](../../../../examples/protocol_models.py), declare each record before the protocol. Pass the named record and positional values in their original Python types. Declare the decimal scale on both sides. Use a typed status field for adapter state. A change to an amount, currency or time needs an explicit method guarantee if a client relies on it. Use a fresh local for a method result or return it directly.

## State transitions

Project status and amount as integers. Require draft before confirmation and confirmed before payment. Preserve amount in both method guarantees. Prove that the client reaches paid and returns the original amount. Reject a version that skips confirmation. Authorization, persistence and transaction isolation remain adapter responsibilities.

The [adapter assumptions](../../../../docs/threat-model.md#protocol-adapters) are premises of the client theorem. A successful check cannot establish that an implementation exists or that a live service follows the contract.

## Composing an adapter client

[The 0.1.4 example](../../../../examples/protocol_models.py) computes a discounted amount before submitting it. Require `bonus < amount`, prove the helper's weaker `bonus <= amount`, and use its guarantee `result == amount - bonus` to justify the port's strictly positive argument. A guarantee of nonnegativity alone loses that fact. Include the resulting amount and the new protocol state in the client contract.

Use a named one-hop import such as `from .helpers import Request, Receipt, make`. Keep the exported helper under outermost `@verified` and import the same model classes explicitly. The checker replays the helper theorem inside the client artifact. At runtime the wrapper checks the original bindings before dispatch. Test a replacement of the client's module binding in both import modes.

The [acceptance set](../../../../docs/ir-rules.md#coverage-and-trust) comprises 141 functions, 51 modules and 637 standalone declarations. Keep adapter implementation tests separate from those proofs.

Audit the [transaction example](../../../../examples/transaction_model.py) to check both the phase and the balance effect. A surviving call deletion can leave the phase correct while losing the balance change.
