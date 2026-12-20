from pyrattle_verify import ensures, requires


@requires(lambda index: -2 <= index < 2)
@ensures(lambda amount, result: result == amount)
def update_slot(amount: int, index: int) -> int:
    slots = [0, 0]
    alias = slots
    alias[index] = amount
    return slots[index]


@ensures(lambda result: result >= 0)
def last_price(price: int) -> int:
    prices = [0]
    history = prices
    if 0 < price <= 100:
        history.append(price)
    return prices[-1]
