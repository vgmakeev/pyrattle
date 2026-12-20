from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda count: count >= 0)
@ensures(lambda result, seed, count: result == seed + count)
def climb(seed: int, count: int) -> int:
    data = [seed]
    left = count
    while left > 0:
        invariant(left >= 0 and data[-1] + left == seed + count)
        decreases(left)
        data.append(seed + count - left + 1)
        left -= 1
    return data[-1]


@requires(lambda items: len(items) >= 1)
@requires(lambda count: count >= 0)
@ensures(lambda items, old_items: len(items) == len(old_items))
@ensures(lambda items, old_items, count: items[-1] == old_items[-1] + count)
@ensures(lambda result, items: result == items[-1])
def raise_top(items: list[int], count: int) -> int:
    alias = items
    original = items[-1]
    size = len(items)
    left = count
    value = 0
    while left > 0:
        invariant(
            left >= 0 and len(items) == size and items[-1] + left == original + count
        )
        decreases(left)
        value = alias.pop()
        items.append(value + 1)
        left -= 1
    return alias[-1]


@requires(lambda items: len(items) == 3)
@ensures(lambda items: len(items) == 0)
@ensures(lambda result: result == 0)
def check_removals(items: list[int]) -> int:
    balance = 0
    taken = 0
    while len(items) > 0:
        invariant(len(items) >= 0 and balance == 0)
        decreases(len(items))
        balance += items[-1]
        taken = items.pop()
        balance -= taken
    return balance
