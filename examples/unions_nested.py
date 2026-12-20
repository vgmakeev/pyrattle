from dataclasses import dataclass

from pyrattle_verify import ensures, requires, verified


@dataclass(frozen=True)
class Ok:
    value: int

    def __post_init__(self) -> None:
        if self.value < 0:
            raise ValueError("negative value")


@dataclass(frozen=True)
class Err:
    code: int

    def __post_init__(self) -> None:
        if self.code <= 0:
            raise ValueError("invalid error code")


Result = Ok | Err


@dataclass(frozen=True)
class Address:
    code: int

    def __post_init__(self) -> None:
        if self.code < 1:
            raise ValueError("invalid code")


@dataclass(frozen=True)
class Order:
    shipping: Address


@dataclass(frozen=True)
class LineItem:
    quantity: int


@verified
@ensures(lambda result, n: isinstance(result, Ok) == (n >= 0))
@ensures(lambda result, n: isinstance(result, Err) or result.value == n)
def classify(n: int) -> Result:
    if n < 0:
        return Err(1)
    return Ok(n)


@verified
@ensures(lambda result: result >= 0)
@ensures(lambda result, res: isinstance(res, Ok) or result == 0)
def or_zero(res: Result) -> int:
    if isinstance(res, Ok):
        return res.value
    return 0


@verified
@ensures(lambda res, result: isinstance(res, Ok) or result < 0)
@ensures(lambda res, result: isinstance(res, Err) or result == res.value)
def signed_result(res: Ok | Err) -> int:
    match res:
        case Ok(value):
            return value
        case Err(code):
            return -code


@verified
@ensures(lambda result, order: result.shipping.code == order.shipping.code)
def copy_order(order: Order) -> Order:
    return Order(Address(order.shipping.code))


@verified
@requires(lambda items: all(row.quantity >= 0 for row in items))
@ensures(lambda result: result >= 0)
def total_quantity(items: list[LineItem]) -> int:
    return sum(row.quantity for row in items)
