# Proving a framework client

Keep framework imports, session acquisition and error recovery in the adapter. Put the business decision and a small `typing.Protocol` in the checked module. The [working examples](../../../examples/framework_boundaries.py) use ordinary named imports. There is no `Ghost` class to instantiate.

## SQLAlchemy and HTTP

Declare integer projections such as `tx_open`, `ledger` and `http_calls` before the method stubs. Attach `@requires` and `@ensures` to methods with ellipsis bodies. Give unchanged fields explicit frame conditions such as `self.ledger == old_self.ledger`. An omitted guarantee cannot be assumed by a caller.

| Operation | Required state | Promised state on return |
|---|---|---|
| Begin | Closed | Open, ledger and call count unchanged |
| Debit | Open, amount positive and funded | Still open, ledger reduced by amount, call count unchanged |
| Commit | Open | Closed, ledger and call count unchanged |
| Notify | Closed, positive amount | Still closed, ledger unchanged, one more HTTP call |

Use outermost `@verified` on the client for method checks around dispatch. The adapter must expose accurate projections, including any implicit ORM transactions. A postcondition failure cannot reverse an external effect. Exercise commit failures, timeouts, idempotency and retries separately. Mutation check — move notification before commit and require a WP failure.

## FastAPI and a repository

Validate the request with strict Pydantic fields. A repository returning `int | None` should state `result is None or result >= 0` when appropriate. Branch on `is None` before arithmetic, then build a named response model on every path. Verify the response constraints and any approval rule explicitly. Test invalid payloads and the actual route separately.

## Mini transitions

Project status and amount as integers. Require draft before confirmation and confirmed before payment. Preserve amount in both method guarantees. Prove that the client reaches paid and returns the original amount. Reject a version that skips confirmation. Authorization, persistence and transaction isolation remain adapter responsibilities.

The [adapter assumptions](../../../docs/threat-model.md#protocol-adapters) are premises of the client theorem. A successful check cannot establish that an implementation exists or that a live service follows the contract.
