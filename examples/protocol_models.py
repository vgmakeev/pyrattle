from datetime import date, datetime, timedelta
from decimal import Decimal
from enum import StrEnum
from typing import Annotated, Literal, Protocol

from pydantic import BaseModel, ConfigDict, Field

from pyrattle_verify import ensures, requires, verified


class OrderStatus(StrEnum):
    DRAFT = "draft"
    CONFIRMED = "confirmed"


class Order(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    currency: Literal["USD", "EUR"]
    delivery: date
    limit: Decimal = Field(decimal_places=2, gt=0)


class Receipt(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    amount: Decimal = Field(decimal_places=2, gt=0)
    currency: Literal["USD", "EUR"]
    issued: datetime


class OrderPort(Protocol):
    status: OrderStatus

    @requires(
        lambda self, amount, order: (
            self.status == OrderStatus.DRAFT and amount <= order.limit
        )
    )
    @ensures(lambda self: self.status == OrderStatus.CONFIRMED)
    @ensures(
        lambda order, amount, now, result: (
            result.amount == amount
            and result.currency == order.currency
            and result.issued == now
        )
    )
    def submit(
        self,
        order: Order,
        amount: Annotated[Decimal, Field(decimal_places=2, gt=0)],
        now: datetime,
        priority: Annotated[int, Field(gt=0)],
    ) -> Receipt: ...


class Schedule(Protocol):
    revisions: int

    @requires(lambda delay: delay >= timedelta(0))
    @ensures(lambda self, old_self: self.revisions == old_self.revisions + 1)
    @ensures(lambda day, result: result >= day)
    def postpone(self, day: date, delay: timedelta, status: OrderStatus) -> date: ...


@verified
@requires(lambda port: port.status == OrderStatus.DRAFT)
@requires(lambda order, amount: amount <= order.limit)
@ensures(lambda port: port.status == OrderStatus.CONFIRMED)
@ensures(
    lambda order, amount, now, result: (
        result.currency == order.currency
        and result.amount == amount
        and result.issued == now
    )
)
def confirm(
    port: OrderPort,
    order: Order,
    amount: Annotated[Decimal, Field(decimal_places=2, gt=0)],
    now: datetime,
    priority: Annotated[int, Field(gt=0)],
) -> Receipt:
    return port.submit(order, amount, now, priority)


@verified
@requires(lambda delay: delay >= timedelta(0))
@ensures(
    lambda schedule, old_schedule: schedule.revisions == old_schedule.revisions + 1
)
@ensures(lambda day, result: result >= day)
def reschedule(
    schedule: Schedule, day: date, delay: timedelta, status: OrderStatus
) -> date:
    return schedule.postpone(day, delay, status)


@verified
@requires(lambda bonus, amount: bonus <= amount)
@ensures(lambda result, amount, bonus: result == amount - bonus)
def compute_payable(
    amount: Annotated[Decimal, Field(decimal_places=2, ge=0)],
    bonus: Annotated[Decimal, Field(decimal_places=2, ge=0)],
) -> Annotated[Decimal, Field(decimal_places=2, ge=0)]:
    return max(amount - bonus, Decimal("0.00"))


@verified
@requires(lambda port: port.status == OrderStatus.DRAFT)
@requires(lambda order, amount, bonus: bonus < amount <= order.limit)
@ensures(lambda port: port.status == OrderStatus.CONFIRMED)
@ensures(lambda result, amount, bonus: result.amount == amount - bonus)
def submit_discounted(
    port: OrderPort,
    order: Order,
    amount: Annotated[Decimal, Field(decimal_places=2, gt=0)],
    bonus: Annotated[Decimal, Field(decimal_places=2, ge=0)],
    now: datetime,
    priority: Annotated[int, Field(gt=0)],
) -> Receipt:
    payable = compute_payable(amount, bonus)
    return port.submit(order, payable, now, priority)
