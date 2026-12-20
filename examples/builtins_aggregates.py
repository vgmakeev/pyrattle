from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda low, high: low <= high)
@ensures(lambda result, low, high: low <= result <= high)
def clamp(x: int, low: int, high: int) -> int:
    return min(high, max(low, x))


@verified
@ensures(lambda result: result >= 0)
@ensures(lambda a, b, result: result == abs(b - a))
def abs_diff(a: int, b: int) -> int:
    return abs(a - b)


@verified
@ensures(lambda items, result: result == any(x < 0 for x in items))
def has_negative(items: list[int]) -> bool:
    return any(x < 0 for x in items)


@verified
@ensures(lambda old_items, v, result: result == sum(old_items) + v)
@ensures(lambda items, result: result == sum(items))
def append_and_sum(items: list[int], v: int) -> int:
    items.append(v)
    return sum(items)


@verified
@requires(lambda items: all(x >= 0 for x in items))
@ensures(lambda result: result >= 0)
def sum_nonnegative_builtin(items: list[int]) -> int:
    return sum(items)
