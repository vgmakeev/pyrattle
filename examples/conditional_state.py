from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda prices: len(prices) == 2)
@ensures(lambda prices, result: result == prices[0])
@ensures(lambda prices, old_prices: prices[1] == old_prices[1])
@ensures(lambda offer, result: not (0 < offer <= 100) or result == offer)
@ensures(lambda offer, old_prices, result: not (offer <= 0) or result == old_prices[0])
@ensures(lambda offer, result: not (offer > 100) or result == 100)
def update_price(prices: list[int], offer: int) -> int:
    if 0 < offer <= 100:
        prices[0] = offer
    elif offer > 100:
        prices[0] = 100
    return prices[0]
