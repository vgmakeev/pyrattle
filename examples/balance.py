from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda balance, amount: 0 < amount <= balance)
@ensures(lambda result: result >= 0)
@ensures(lambda balance, amount, result: result + amount == balance)
def withdraw(balance: int, amount: int) -> int:
    return balance - amount


@verified
@requires(lambda balance: balance >= 0)
@ensures(lambda result, balance: 0 <= result <= balance)
def try_payment(balance: int, amount: int) -> int:
    if amount <= 0:
        return balance
    if balance < amount:
        return balance
    return withdraw(balance, amount)
