from pyrattle_verify import ensures, requires


@requires(lambda stock, quantity: 0 < quantity <= stock)
@ensures(lambda result: result >= 0)
@ensures(lambda stock, quantity, result: result + quantity == stock)
def reserve(stock: int, quantity: int) -> int:
    return adjust(stock, -quantity)


@requires(lambda stock, delta: 0 <= stock + delta)
@ensures(lambda stock, delta, result: result == stock + delta)
def adjust(stock: int, delta: int) -> int:
    return stock + delta
