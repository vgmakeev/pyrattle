from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda items: len(items) == 2)
@requires(lambda slot: -2 <= slot < 2)
@requires(lambda count: count >= 0)
@ensures(
    lambda items, old_items, count: (
        items[0] + items[1] == old_items[0] + old_items[1] + count
    )
)
@ensures(lambda items, result: result == items[0] + items[1])
def credit_slot(items: list[int], slot: int, count: int) -> int:
    alias = items
    a = items[0]
    b = items[1]
    initial = a + b
    left = count
    current = 0
    while left > 0:
        invariant(left >= 0 and items[0] + items[1] + left == initial + count)
        decreases(left)
        current = alias[slot]
        items[slot] = current + 1
        left -= 1
    return initial + count


@requires(lambda items: len(items) == 2 and items[0] >= 0 and items[1] >= 0)
@ensures(lambda result: result >= 0)
def sum_nonnegative(items: list[int]) -> int:
    left = len(items)
    total = 0
    current = 0
    while left > 0:
        invariant(0 <= left <= len(items) and total >= 0)
        decreases(left)
        current = items[left - 1]
        total += current
        left -= 1
    return total
