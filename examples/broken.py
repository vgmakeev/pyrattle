from pyrattle_verify import ensures, requires


@requires(
    lambda paid, refunded, requested: 0 <= refunded <= paid and 0 < requested <= paid
)
@ensures(lambda result, paid: result <= paid)
def refund(paid: int, refunded: int, requested: int) -> int:
    return refunded + requested
