from pyrattle_verify import ensures


@ensures(lambda cents, result: result == cents + cents + 1)
def pair_price(cents: int) -> int:
    total: int = cents * 2
    total += 1
    return total


@ensures(lambda result: 0 <= result <= 100)
def confirmed_discount(percent: int, expected: int) -> int:
    return 0 if not 0 <= percent <= 100 or percent != expected else percent
