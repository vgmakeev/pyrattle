try:
    from pyrattle_verify import ensures, requires, verified
except ImportError:

    def verified[T](fn: T) -> T:
        return fn

    def requires(predicate: object):
        return lambda fn: fn

    ensures = requires


@verified
@requires(lambda count: count > 0)
@ensures(lambda count, result: result == count - 1)
def consume_one(count: int) -> int:
    return count - 1
