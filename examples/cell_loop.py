from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda amounts: len(amounts) == 2)
@requires(lambda count: count >= 0)
@ensures(lambda amounts, old_amounts, count: amounts[0] == old_amounts[0] + count)
@ensures(lambda amounts, old_amounts: amounts[1] == old_amounts[1])
@ensures(lambda amounts, result: result == amounts[0])
def credit_each(amounts: list[int], count: int) -> int:
    alias = amounts
    initial = amounts[0]
    left = count
    while left > 0:
        invariant(left >= 0 and amounts[0] + left == initial + count)
        decreases(left)
        alias[-2] = amounts[0] + 1
        left -= 1
    return amounts[0]


@requires(lambda stock: len(stock) == 2)
@requires(lambda count: count >= 0)
@ensures(lambda stock, old_stock: stock[0] + stock[1] == old_stock[0] + old_stock[1])
@ensures(lambda stock, old_stock, count: stock[1] == old_stock[1] + count)
@ensures(lambda result, count: result == count)
def shift(stock: list[int], count: int) -> int:
    first = stock[0]
    last = stock[1]
    left = count
    while left > 0:
        invariant(
            left >= 0
            and stock[0] + stock[1] == first + last
            and stock[1] + left == last + count
        )
        decreases(left)
        stock[0] = stock[0] - 1
        stock[1] = stock[1] + 1
        left -= 1
    return count - left


@requires(lambda items: len(items) == 1 and items[0] >= 0)
@ensures(lambda result: result == 0)
@ensures(lambda items: items[0] == 0)
def drain(items: list[int]) -> int:
    while items[0] > 0:
        invariant(items[0] >= 0)
        decreases(items[0])
        if items[0] >= 2:
            items[0] -= 2
        else:
            items[0] -= 1
    return items[0]
