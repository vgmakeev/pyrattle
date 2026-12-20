from pyrattle_verify import ensures, requires


@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == items[0])
@ensures(lambda items, old_items: items[1] == old_items[1])
@ensures(lambda amount, result: not (0 < amount <= 100) or result == amount)
@ensures(lambda amount, result: not (amount > 100) or result == 100)
def offer(items: list[int], amount: int) -> int:
    if amount > 0:
        if amount <= 100:
            items[0] = amount
        else:
            items[0] = 100
    return items[0]


@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == items[0])
@ensures(lambda items, old_items: items[1] == old_items[1])
def forward(items: list[int], amount: int) -> int:
    return offer(items, amount)


@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == items[0])
@ensures(lambda items, old_items: items[1] == old_items[1])
def choose(items: list[int], amount: int) -> int:
    selected = forward(items, amount)
    return selected
