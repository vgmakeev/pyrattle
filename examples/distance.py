from pyrattle_verify import ensures


@ensures(lambda result: result >= 0)
@ensures(lambda result, x, y: result >= x - y and result >= y - x)
def distance(x: int, y: int) -> int:
    delta = x - y
    if delta < 0:
        return -delta
    return delta
