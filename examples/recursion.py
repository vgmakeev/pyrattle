from pyrattle_verify import decreases, ensures, requires


@requires(lambda n: n >= 0)
@ensures(lambda base, n, result: result == base + n)
def countdown_add(base: int, n: int) -> int:
    decreases(n)
    if n == 0:
        return base
    return countdown_add(base + 1, n - 1)


@requires(lambda n: n >= 0)
@ensures(lambda n, result: result == 2 * n)
def double_rec(n: int) -> int:
    decreases(n)
    if n == 0:
        return 0
    return double_rec(n - 1) + 2


@requires(lambda n: n >= 0)
@ensures(lambda result: result >= 0)
def fib_nonneg(n: int) -> int:
    decreases(n)
    if n <= 1:
        return n
    return fib_nonneg(n - 1) + fib_nonneg(n - 2)


@requires(lambda items, n: 0 <= n <= len(items))
@requires(lambda items: all(x >= 0 for x in items))
@ensures(lambda result: result >= 0)
def sum_prefix(items: list[int], n: int) -> int:
    decreases(n)
    if n == 0:
        return 0
    last = items[n - 1]
    return last + sum_prefix(items, n - 1)
