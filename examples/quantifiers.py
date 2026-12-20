from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda items: all(x >= 0 for x in items))
@ensures(lambda result: result >= 0)
def sum_nonnegative(items: list[int]) -> int:
    i = 0
    total = 0
    value = 0
    while i < len(items):
        invariant(0 <= i <= len(items) and total >= 0 and all(x >= 0 for x in items))
        decreases(len(items) - i)
        value = items[i]
        total += value
        i += 1
    return total


@ensures(lambda items, result: 0 <= result <= len(items))
def count_positive(items: list[int]) -> int:
    i = 0
    count = 0
    value = 0
    while i < len(items):
        invariant(0 <= count <= i <= len(items))
        decreases(len(items) - i)
        value = items[i]
        if value > 0:
            count += 1
        i += 1
    return count


@requires(lambda items: len(items) > 0)
@ensures(lambda items, result: all(result >= x for x in items))
def max_element(items: list[int]) -> int:
    best = items[0]
    i = 0
    value = 0
    while i < len(items):
        invariant(0 <= i <= len(items) and all(best >= items[j] for j in range(i)))
        decreases(len(items) - i)
        value = items[i]
        if value > best:  # noqa: PLR1730 - exercise the verified branch instruction
            best = value
        i += 1
    return best


@requires(lambda items: all(x >= 0 for x in items))
@ensures(lambda items, old_items: len(items) == len(old_items))
@ensures(lambda items: all(x > 0 for x in items))
def increment_all(items: list[int]) -> int:
    i = 0
    value = 0
    while i < len(items):
        invariant(
            0 <= i <= len(items)
            and all(items[j] > 0 for j in range(i))
            and all(items[j] >= 0 for j in range(i, len(items)))
        )
        decreases(len(items) - i)
        value = items[i]
        items[i] = value + 1
        i += 1
    return i
