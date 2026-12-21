# PyRattle examples

In 0.1.7 these 51 modules contain all 141 functions in the [acceptance suite](../pyproject.toml). Start with [setup](../README.md#try-it), then run these commands from the repository root. Replace the module path with any entry below.

```sh
uv run --no-sync pyrattle doctor --strict
uv run --no-sync pyrattle check examples/maximum.py --wp-only --no-cache --json --emit maximum.antt
uv run --no-sync pyrattle replay maximum.antt --json
```

Choose a fresh filename for each emission. Use `uv run --no-sync pyrattle check --wp-only --no-cache` to verify the whole configured suite. For proof scope and assumptions, see [IR rules](../docs/ir-rules.md).

## Contracts & Arithmetic

| Module | Functions | What to look for |
|---|---|---|
| [maximum.py](maximum.py) | `maximum` | Prove two lower bounds on a result. |
| [distance.py](distance.py) | `distance` | Handle both orderings of two integers. |
| [balance.py](balance.py) | `withdraw`, `try_payment` | Guard a call and account for the withdrawn amount. |
| [stock.py](stock.py) | `reserve`, `adjust` | Prevent negative stock after an adjustment. |
| [optional_dependency.py](optional_dependency.py) | `consume_one` | Check contracts in CI and run with a standard-library fallback. |
| [pricing.py](pricing.py) | `pair_price`, `confirmed_discount` | Explore a weak contract with the mutation auditor. |
| [shipping.py](shipping.py) | `delivery_fee`, `delivery_days` | Follow conditional fee and delivery rules. |
| [transfer.py](transfer.py) | `positive_part`, `transfer`, `credit` | Compose helpers with a transfer contract. |
| [arithmetic_divmod.py](arithmetic_divmod.py) | `split_bill`, `fee_bps`, `half_floor` | Check divisor bounds, floor division and remainders. |
| [conditional_calls.py](conditional_calls.py) | `offer`, `choose`, `record_offer`, `log_offer` | Compose conditional updates and preserve untouched fields. |
| [cascade.py](cascade.py) | `offer`, `forward`, `choose` | Carry postconditions across several calls. |
| [builtins_aggregates.py](builtins_aggregates.py) | `clamp`, `abs_diff`, `has_negative`, `append_and_sum`, `sum_nonnegative_builtin` | Combine min, max, abs, any and sum. |

## Loops & Recursion

| Module | Functions | What to look for |
|---|---|---|
| [batches.py](batches.py) | `triple`, `available`, `spread` | Unroll fixed ranges. |
| [loops.py](loops.py) | `parity`, `count` | Track loop invariants and decreasing measures. |
| [branch_loop.py](branch_loop.py) | `process_pairs` | Make progress with different step sizes. |
| [nested.py](nested.py) | `pack` | Prove a nested loop terminates. |
| [packing.py](packing.py) | `pack_pairs` | Count pairs through nested iterations. |
| [recursion.py](recursion.py) | `countdown_add`, `double_rec`, `fib_nonneg`, `sum_prefix` | Use a decreasing argument, including two recursive calls. |
| [cell_loop.py](cell_loop.py) | `credit_each`, `shift`, `drain` | Preserve an invariant while updating list cells. |
| [index_loop.py](index_loop.py) | `credit_slot`, `sum_nonnegative` | Bound a symbolic slot or a moving index. |
| [resize_loop.py](resize_loop.py) | `extend_by`, `empty`, `build` | Track growth and removal in a loop. |
| [stack_loop.py](stack_loop.py) | `climb`, `raise_top`, `check_removals` | Relate the last element to the iteration count. |

## Collections & Quantifiers

| Module | Functions | What to look for |
|---|---|---|
| [local_total.py](local_total.py) | `add`, `price` | Read through a local alias. |
| [collections_total.py](collections_total.py) | `add_pairs`, `basket_total`, `double_total` | Accumulate over ranges and lists. |
| [quantifiers.py](quantifiers.py) | `sum_nonnegative`, `count_positive`, `max_element`, `increment_all` | State element and prefix properties for arbitrary lengths. |
| [state.py](state.py) | `transfer`, `record_payment`, `default_zero`, `push`, `replace_last` | Relate mutable inputs to snapshots and handle an optional integer. |
| [effects.py](effects.py) | `credit`, `record`, `book`, `book_twice` | Compose list and dictionary effects. |
| [conditional_state.py](conditional_state.py) | `update_price` | Specify conditional updates. |
| [slots.py](slots.py) | `update_slot`, `last_price` | Normalize negative indices and prove bounds. |
| [resize.py](resize.py) | `append_pair`, `append_previous` | Append elements while tracking earlier values. |
| [stack.py](stack.py) | `pop_latest`, `take_top`, `swap_top` | Read and replace the top of a stack. |
| [stack_calls.py](stack_calls.py) | `take_top`, `push_back`, `swap_top` | Pass a stack through multiple checked calls. |
| [tail.py](tail.py) | `take_pair`, `replace_top` | Remove a pair or replace the last value. |
| [pop_index.py](pop_index.py) | `take_and_sum`, `remove_at` | Remove at a symbolic position. |

## Pydantic & Dataclasses

| Module | Functions | What to look for |
|---|---|---|
| [quantity.py](quantity.py) | `take_one` | Use a validated input bound. |
| [payment.py](payment.py) | `can_confirm`, `confirm_response` | Check a Boolean decision and a validated response. |
| [pydantic_models.py](pydantic_models.py) | `make_interval`, `interval_width`, `settle`, `first_price` | Prove constructor bounds and cross-field invariants. |
| [dataclasses_stdlib.py](dataclasses_stdlib.py) | `discount_quote`, `extend_quote`, `close_quote` | Preserve a frozen record’s post-init guards. |

## Business Type Models

| Module | Functions | What to look for |
|---|---|---|
| [enums_fsm.py](enums_fsm.py) | `confirm`, `pay`, `cancel`, `advance` | Specify legal enum transitions with disjunctions and tuple membership. |
| [temporal.py](temporal.py) | `extend_window`, `windows_disjoint`, `renew` | Check intervals, dates, UTC timestamps and durations. |
| [money_decimal.py](money_decimal.py) | `apply_discount`, `split_amount`, `transfer_same_currency` | Keep fixed-scale amounts exact across splits and currency checks. |
| [strings_ownership.py](strings_ownership.py) | `checked_owner`, `read_code`, `register` | Compare Unicode strings and require a nonempty code. |

## Protocols & Context Rollback

| Module | Functions | What to look for |
|---|---|---|
| [binary_receipts.py](binary_receipts.py) | `has_header`, `checked_digest`, `handoff` | Check byte prefixes, exact digests and two protocol stages. |
| [framework_boundaries.py](framework_boundaries.py) | `settle_and_notify`, `available_after`, `charge`, `pay_order` | Order effects and handle an optional adapter result. |
| [protocol_models.py](protocol_models.py) | `confirm`, `reschedule`, `compute_payable`, `submit_discounted` | Call a decimal helper inside a typed protocol client. |
| [transaction_model.py](transaction_model.py) | `post_entry` | Audit a transaction against its phase and balance change. |
| [exceptions_context.py](exceptions_context.py) | `explicit_cleanup`, `managed_cleanup`, `commit_on_return` | Compare explicit cleanup with context exit on return or exception. |

## Unions & Nested Records

| Module | Functions | What to look for |
|---|---|---|
| [record_lists.py](record_lists.py) | `cart_subtotal`, `add_line_item`, `replace_last_item` | Sum products on the same row and prove append and replacement deltas. |
| [unions_nested.py](unions_nested.py) | `classify`, `or_zero`, `signed_result`, `copy_order`, `total_quantity` | Handle both outcomes, nested fields and lists of records. |

## Sets, Dictionaries & Graphs

| Module | Functions | What to look for |
|---|---|---|
| [sets_dicts_graphs.py](sets_dicts_graphs.py) | `grant`, `revoke`, `reserve`, `add_edge` | Guard keyed lookups, preserve set inclusion and enforce increasing ranks. |

## Safety Shield

| Module | Functions | What to look for |
|---|---|---|
| [safety_shield.py](safety_shield.py) | `remaining_percent`, `first_item`, `add_ticket`, `transfer_between`, `available_percent`, `move_funds` | Carry Annotated bounds across calls and separate mutable arguments. |

## Outside the proof count

[broken.py](broken.py) deliberately permits an excessive refund. [reservation.py](reservation.py) runs a SQLite adapter around the verified stock rule. Its database behavior is outside the proof.
