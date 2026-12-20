from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda n: n >= 0)
@ensures(lambda result: 0 <= result <= 1)
def parity(n: int) -> int:
    left = n
    while 2 <= left:
        invariant(left >= 0)
        decreases(left)
        left = left - 2
    return left


@requires(lambda n, start, scale: n >= 0 and start >= 0 and scale >= 0)
@ensures(lambda result: result >= 0)
def count(n: int, start: int, scale: int) -> int:
    left = n
    first = start
    second = 0
    while left > 0:
        invariant(left >= 0 and first >= 0 and second >= 0)
        decreases(left)
        left = left - 1
        first = first + scale
        second = second + first
    return second
