from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda n: n >= 0)
@ensures(lambda result, n: result == n)
def process_pairs(n: int) -> int:
    left = n
    done = 0
    while left > 0:
        invariant(left >= 0 and done + left == n)
        decreases(left)
        if left >= 2:
            left -= 2
            done += 2
        else:
            left -= 1
            done += 1
    return done
