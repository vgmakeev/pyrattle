from pyrattle_verify import ensures


@ensures(lambda x, y, result: result == x + y)
def add(x: int, y: int) -> int:
    return x + y


@ensures(lambda x, y, result: result == x + y)
def price(x: int, y: int) -> int:
    items = [x, y]
    alias = items
    total = add(x, y)
    alias[1] = total
    return items[-1]
