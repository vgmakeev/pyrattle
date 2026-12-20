from pyrattle_verify import ensures


@ensures(lambda result, x, y: result >= x and result >= y)
def maximum(x: int, y: int) -> int:
    if x < y:
        return y
    return x
