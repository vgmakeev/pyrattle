from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda balances: len(balances) == 2)
@ensures(
    lambda balances, old_balances: (
        balances[0] + balances[1] == old_balances[0] + old_balances[1]
    )
)
@ensures(lambda balances, result: result == balances[1])
def transfer(balances: list[int], amount: int) -> int:
    source = balances[0]
    target = balances[1]
    balances[0] = source - amount
    balances[1] = target + amount
    return balances[1]


@verified
@ensures(lambda counts, result: counts["paid"] == result)
@ensures(
    lambda old_counts, result: (
        "paid" not in old_counts or result == old_counts["paid"] + 1
    )
)
@ensures(lambda old_counts, result: "paid" in old_counts or result == 1)
def record_payment(counts: dict[str, int]) -> int:
    current = counts.get("paid", 0)
    counts["paid"] = current + 1
    return counts["paid"]


@verified
@ensures(lambda value, result: value is None or result == value)
@ensures(lambda value, result: value is not None or result == 0)
def default_zero(value: int | None) -> int:
    if value is None:
        return 0
    return value


@verified
@ensures(lambda items, old_items: len(items) == len(old_items) + 1)
@ensures(lambda items, value: items[-1] == value)
def push(items: list[int], value: int) -> int:
    items.append(value)
    return len(items)


@verified
@requires(lambda items: len(items) > 0)
@ensures(lambda old_items, result: result == old_items[0])
@ensures(lambda items, value: items[-1] == value)
def replace_last(items: list[int], value: int) -> int:
    first = items[0]
    items[-1] = value
    return first
