from pyrattle_verify import ensures


@ensures(lambda items, old_items: len(items) == len(old_items) + 2)
@ensures(lambda items, value: items[-2] == value and items[-1] == value + 1)
@ensures(lambda result, value: result == value + 1)
def append_pair(items: list[int], value: int) -> int:
    items.append(value)
    items.append(value + 1)
    return items[-1]


@ensures(lambda items, old_items: len(items) == len(old_items) + 1)
@ensures(lambda items, value: items[-1] == value - 1)
@ensures(lambda items, result: result == len(items))
def append_previous(items: list[int], value: int) -> int:
    items.append(value - 1)
    return len(items)
