from pyrattle_verify import ensures, requires


@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == items[0])
@ensures(lambda amount, result: not (amount > 0) or result == amount)
def offer(items: list[int], amount: int) -> int:
    if amount > 0:
        items[0] = amount
    return items[0]


@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == items[0])
@ensures(lambda items, old_items: items[1] == old_items[1])
def choose(items: list[int], amount: int) -> int:
    alias = items
    selected = offer(alias, amount)
    return selected


@ensures(lambda audit, amount: not (amount > 0) or audit["offer"] == amount)
@ensures(lambda amount, result: result == amount)
def record_offer(audit: dict[str, int], amount: int) -> int:
    if amount > 0:
        audit["offer"] = amount
    return amount


@requires(lambda audit: "account" in audit)
@ensures(lambda audit, old_audit: audit["account"] == old_audit["account"])
@ensures(lambda amount, result: result == amount)
def log_offer(audit: dict[str, int], amount: int) -> int:
    return record_offer(audit, amount)
