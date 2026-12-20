from pyrattle_verify import ensures, requires


@requires(lambda items: len(items) >= 2)
@ensures(lambda items, old_items: len(items) == len(old_items) - 2)
@ensures(lambda result, old_items: result == old_items[-1] + old_items[-2])
def take_pair(items: list[int]) -> int:
    last = items.pop()
    previous = items.pop()
    return last + previous


@requires(lambda items: len(items) >= 1)
@ensures(lambda items, old_items: len(items) == len(old_items))
@ensures(lambda items, value: items[-1] == value)
@ensures(lambda result, old_items: result == old_items[-1])
def replace_top(items: list[int], value: int) -> int:
    previous = items.pop()
    items.append(value)
    return previous
