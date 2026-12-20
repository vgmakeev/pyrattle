from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda balances: len(balances) == 2)
@requires(lambda amount: amount >= 0)
@ensures(lambda balances, old_balances, amount: balances[0] == old_balances[0] + amount)
@ensures(lambda balances, result: result == balances[0])
def credit(balances: list[int], amount: int) -> int:
    current = balances[0]
    balances[0] = current + amount
    return balances[0]


@verified
@ensures(lambda audit, amount: audit["last_credit"] == amount)
def record(audit: dict[str, int], amount: int) -> int:
    audit["last_credit"] = amount
    return amount


@verified
@requires(lambda accounts: len(accounts) == 2)
@requires(lambda amount: amount >= 0)
@ensures(lambda accounts, old_accounts, amount: accounts[0] == old_accounts[0] + amount)
@ensures(lambda accounts, old_accounts: accounts[1] == old_accounts[1])
@ensures(lambda log, amount: log["last_credit"] == amount)
@ensures(lambda accounts, result: result == accounts[0])
def book(accounts: list[int], log: dict[str, int], amount: int) -> int:
    alias = accounts
    balance = credit(alias, amount)
    record(log, amount)
    return balance


@verified
@requires(lambda accounts: len(accounts) == 2)
@requires(lambda amount: amount >= 0)
@ensures(
    lambda accounts, old_accounts, amount: accounts[0] == old_accounts[0] + 2 * amount
)
@ensures(lambda accounts, old_accounts: accounts[1] == old_accounts[1])
@ensures(lambda log, amount: log["last_credit"] == amount)
@ensures(lambda result, accounts: result == accounts[0])
def book_twice(accounts: list[int], log: dict[str, int], amount: int) -> int:
    book(accounts, log, amount)
    return book(accounts, log, amount)
