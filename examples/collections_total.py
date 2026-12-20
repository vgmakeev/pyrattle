from pyrattle_verify import ensures, invariant, requires


@requires(lambda count: count >= 0)
@ensures(lambda start, count, result: result == start + count * 2)
def add_pairs(start: int, count: int) -> int:
    total = start
    for i in range(count):
        invariant(total == start + i * 2)
        total += 2
    return total


@requires(lambda items: len(items) == 3)
@ensures(lambda items, result: result == items[0] + items[1] + items[2])
def basket_total(items: list[int]) -> int:
    total = 0
    for price in items:
        total += price
    return total


@requires(lambda items: len(items) == 2)
@ensures(lambda items, result: result == (items[0] + items[1]) * 2)
@ensures(lambda items, old_items: items[0] == old_items[0] and items[1] == old_items[1])
def double_total(items: list[int]) -> int:
    doubled = [price * 2 for price in items]
    first = doubled[0]
    second = doubled[1]
    return first + second
