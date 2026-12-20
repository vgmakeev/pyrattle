from pyrattle_verify import decreases, ensures, invariant, requires


@ensures(lambda result: result >= 0)
@ensures(lambda x, result: result >= x)
def positive_part(x: int) -> int:
    if x < 0:
        return 0
    return x


@requires(lambda amount: amount >= 0)
@ensures(lambda amount, start, result: result == start + amount)
def transfer(start: int, amount: int) -> int:
    remaining = amount
    credited = start
    while remaining > 0:
        invariant(0 <= remaining and credited + remaining == start + amount)
        decreases(remaining)
        remaining = remaining - 1
        credited = credited + 1
    return credited


@ensures(lambda result, start: result >= start)
def credit(start: int, requested: int) -> int:
    amount = positive_part(requested)
    assert amount >= 0
    return transfer(start, amount)
