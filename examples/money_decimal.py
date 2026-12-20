from decimal import Decimal
from typing import Annotated, Literal

from pydantic import BaseModel, ConfigDict, Field

from pyrattle_verify import ensures, requires, verified


class Money(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    amount: Decimal = Field(decimal_places=2, ge=0)
    currency: Literal["USD", "EUR"]


@verified
@requires(lambda amount, discount: Decimal("0.00") <= discount <= amount)
@ensures(lambda amount, discount, result: result + discount == amount)
def apply_discount(
    amount: Annotated[Decimal, Field(decimal_places=2)],
    discount: Annotated[Decimal, Field(decimal_places=2)],
) -> Annotated[Decimal, Field(decimal_places=2, ge=0)]:
    return amount - discount


@verified
@requires(lambda people: people > 0)
@ensures(
    lambda amount, people, result: (
        0 <= int(amount * 100) % people < people
        and result * people + int(amount * 100) % people == int(amount * 100)
    )
)
def split_amount(
    amount: Annotated[Decimal, Field(decimal_places=2, ge=0)], people: int
) -> int:
    minor_units = int(amount * 100)
    return minor_units // people


@verified
@requires(lambda balance, debit: balance.currency == debit.currency)
@requires(lambda balance, debit: debit.amount <= balance.amount)
@ensures(lambda result, balance: result.currency == balance.currency)
@ensures(lambda balance, debit, result: result.amount + debit.amount == balance.amount)
def transfer_same_currency(balance: Money, debit: Money) -> Money:
    return Money(amount=balance.amount - debit.amount, currency=debit.currency)
