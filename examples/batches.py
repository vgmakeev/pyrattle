from pyrattle_verify import ensures


@ensures(lambda amount, result: result == 3 * amount)
def triple(amount: int) -> int:
    total = 0
    for _ in range(3):
        total += amount
    return total


@ensures(lambda result: 0 <= result <= 2)
def available(first: int, second: int) -> int:
    count = 0
    for stock in (first, second):
        if stock < 0:
            break
        if stock == 0:
            continue
        count += 1
    return count


@ensures(lambda first, last, result: result == last - first)
def spread(first: int, middle: int, last: int) -> int:
    delta = 0
    for price in [first, middle, last][::-2]:
        delta = price - delta
    return -delta
