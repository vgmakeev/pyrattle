from enum import StrEnum
from typing import Literal

from pydantic import BaseModel, ConfigDict

from pyrattle_verify import ensures, requires, verified


class OrderStatus(StrEnum):
    DRAFT = "draft"
    CONFIRMED = "confirmed"
    PAID = "paid"
    CANCELLED = "cancelled"


class Order(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    status: OrderStatus
    currency: Literal["USD", "EUR"]


@verified
@requires(lambda status: status == OrderStatus.DRAFT)
@ensures(lambda result: result == OrderStatus.CONFIRMED)
def confirm(status: OrderStatus) -> OrderStatus:
    return OrderStatus.CONFIRMED


@verified
@requires(lambda order: order.status == OrderStatus.CONFIRMED)
@requires(lambda order, currency: order.currency == currency)
@ensures(lambda result: result.status == OrderStatus.PAID)
@ensures(lambda order, result: result.currency == order.currency)
def pay(order: Order, currency: Literal["USD", "EUR"]) -> Order:
    return Order(status=OrderStatus.PAID, currency=currency)


@verified
@requires(lambda status: status != OrderStatus.PAID)
@ensures(lambda result: result == OrderStatus.CANCELLED)
def cancel(status: OrderStatus) -> OrderStatus:
    match status:
        case OrderStatus.DRAFT | OrderStatus.CONFIRMED:
            return OrderStatus.CANCELLED
        case _:
            return status
