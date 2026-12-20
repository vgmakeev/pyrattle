from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda count: count >= 0)
@ensures(lambda items, old_items, count: len(items) == len(old_items) + count)
@ensures(lambda items, result: result == len(items))
def extend_by(items: list[int], count: int) -> int:
    alias = items
    original = len(items)
    left = count
    while left > 0:
        invariant(left >= 0 and len(items) + left == original + count)
        decreases(left)
        alias.append(left)
        left -= 1
    return len(items)


@ensures(lambda items: len(items) == 0)
@ensures(lambda result, old_items: result == len(old_items))
def empty(items: list[int]) -> int:
    removed = 0
    initial = len(items)
    while len(items) > 0:
        invariant(len(items) >= 0 and removed + len(items) == initial)
        decreases(len(items))
        items.pop()
        removed += 1
    return removed


@requires(lambda n: n >= 0)
@ensures(lambda result, n: result == n)
def build(n: int) -> int:
    data = []
    left = n
    while left > 0:
        invariant(left >= 0 and len(data) + left == n)
        decreases(left)
        data.append(left)
        left -= 1
    return len(data)
