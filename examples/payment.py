from typing import Literal

from pydantic import BaseModel, ConfigDict, Field, validate_call

from pyrattle_verify import ensures, verified


class Order(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, revalidate_instances="always")
    id: int = Field(gt=0)
    total: int = Field(gt=0)


class PaymentResponse(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True, revalidate_instances="always")
    order_id: int = Field(gt=0)
    amount: int = Field(gt=0)
    status: Literal["paid", "failed"]


@validate_call(validate_return=True)
@ensures(
    lambda order, payment, result: (
        result
        == (
            payment.order_id == order.id
            and payment.amount == order.total
            and payment.status == "paid"
            and payment.amount > 0
        )
    )
)
def can_confirm(order: Order, payment: PaymentResponse) -> bool:
    return (
        payment.status == "paid"
        and payment.order_id == order.id
        and payment.amount == order.total
    )


@verified
def confirm_response(order: Order, content: bytes) -> bool:
    payment = PaymentResponse.model_validate_json(content)
    return can_confirm(order, payment)
