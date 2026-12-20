from pyrattle_verify import ensures, requires


@requires(lambda index: -2 <= index < 2)
@ensures(lambda result, x, y: result == x + y)
def take_and_sum(x: int, y: int, index: int) -> int:
    items = [x, y]
    alias = items
    taken = alias.pop(index)
    left = items[0]
    return taken + left


@requires(lambda items: len(items) == 3)
@requires(lambda position: -2 <= position <= 3)
@ensures(lambda items: len(items) == 2)
@ensures(
    lambda items, old_items, result: (
        result + items[0] + items[1] == old_items[0] + old_items[1] + old_items[2]
    )
)
def remove_at(items: list[int], position: int) -> int:
    return items.pop(position - 1)
