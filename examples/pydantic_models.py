from typing import Self

from pydantic import BaseModel, ConfigDict, Field, model_validator

from pyrattle_verify import ensures, requires, verified


class Range(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    low: int = Field(ge=0)
    high: int = Field(le=100)

    @model_validator(mode="after")
    def ordered(self) -> Self:
        if self.low > self.high:
            raise ValueError("reversed interval")
        return self


class TransferOrder(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    balance: int = Field(ge=0)
    amount: int = Field(gt=0)
    fee: int = Field(ge=0)

    @model_validator(mode="after")
    def funded(self) -> Self:
        if self.amount + self.fee > self.balance:
            raise ValueError("insufficient balance")
        return self


class TransferReceipt(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    debited: int = Field(gt=0)
    remaining: int = Field(ge=0)
    opening: int = Field(gt=0)

    @model_validator(mode="after")
    def reconciled(self) -> Self:
        if self.debited + self.remaining != self.opening:
            raise ValueError("unbalanced receipt")
        return self


class Cart(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    items: list[int]
    discount: int | None


@verified
@requires(lambda low, high: 0 <= low <= high <= 100)
@ensures(lambda result, low, high: result.low == low and result.high == high)
def make_interval(low: int, high: int) -> Range:
    return Range(low=low, high=high)


@verified
@ensures(lambda result: 0 <= result <= 100)
def interval_width(interval: Range) -> int:
    return interval.high - interval.low


@verified
@ensures(lambda order, result: result.debited == order.amount + order.fee)
def settle(order: TransferOrder) -> TransferReceipt:
    debit = order.amount + order.fee
    return TransferReceipt(
        debited=debit, remaining=order.balance - debit, opening=order.balance
    )


@verified
@ensures(lambda result: result >= 0)
def first_price(cart: Cart) -> int:
    if len(cart.items) == 0:
        return 0
    price = cart.items[0]
    if cart.discount is None:
        if price < 0:
            return 0
        return price
    if price < cart.discount:
        return 0
    return price - cart.discount
