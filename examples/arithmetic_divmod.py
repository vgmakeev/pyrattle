from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda total, people: total >= 0 and people > 0)
@ensures(
    lambda result, total, people: (
        0 <= total % people < people and result * people + total % people == total
    )
)
def split_bill(total: int, people: int) -> int:
    share = total // people
    rem = total % people
    assert 0 <= rem < people and share * people + rem == total
    return share


@verified
@requires(lambda amount: amount >= 0)
@ensures(lambda result, amount: 0 <= result <= amount)
def fee_bps(amount: int) -> int:
    return amount * 25 // 10000


@verified
@requires(lambda n: n >= 0)
@ensures(lambda n, result: 0 <= result <= n and 2 * result <= n)
def half_floor(n: int) -> int:
    return n // 2
