from dataclasses import dataclass
from datetime import date
from decimal import Decimal
from enum import StrEnum
from typing import Annotated

from pyrattle_verify import ensures, requires, verified


class Status(StrEnum):
    OPEN = "open"
    CLOSED = "closed"


@dataclass(frozen=True, slots=True)
class Quote:
    price: Annotated[Decimal, 2]
    issued: date
    expires: date
    status: Status

    def __post_init__(self) -> None:
        if self.price < Decimal("0.00"):
            raise ValueError("negative price")
        if self.issued > self.expires:
            raise ValueError("inverted interval")


@verified
@requires(lambda q, discount: Decimal("0.00") <= discount <= q.price)
@ensures(lambda q, discount, result: result.price == q.price - discount)
def discount_quote(q: Quote, discount: Annotated[Decimal, 2]) -> Quote:
    return Quote(q.price - discount, q.issued, q.expires, q.status)


@verified
@ensures(lambda q, until, result: result.expires == max(q.expires, until))
def extend_quote(q: Quote, until: date) -> Quote:
    return Quote(q.price, q.issued, max(until, q.expires), q.status)


@verified
@requires(lambda q: q.status == Status.OPEN)
@ensures(lambda result: result.status == Status.CLOSED)
def close_quote(q: Quote) -> Quote:
    return Quote(q.price, q.issued, q.expires, Status.CLOSED)
