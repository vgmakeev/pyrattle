from typing import Annotated, Protocol

from pydantic import BaseModel, ConfigDict, Field

from pyrattle_verify import ensures, requires, verified


class Settlement(Protocol):
    tx_open: int
    ledger: int
    http_calls: int

    @requires(lambda self: self.tx_open == 0)
    @ensures(
        lambda self, old_self: (
            self.tx_open == 1
            and self.ledger == old_self.ledger
            and self.http_calls == old_self.http_calls
        )
    )
    def begin_tx(self) -> None: ...

    @requires(lambda self, amount: self.tx_open == 1 and 0 < amount <= self.ledger)
    @ensures(
        lambda self, old_self, amount: (
            self.tx_open == 1
            and self.ledger == old_self.ledger - amount
            and self.http_calls == old_self.http_calls
        )
    )
    def record_debit(self, amount: int) -> None: ...

    @requires(lambda self: self.tx_open == 1)
    @ensures(
        lambda self, old_self: (
            self.tx_open == 0
            and self.ledger == old_self.ledger
            and self.http_calls == old_self.http_calls
        )
    )
    def commit_tx(self) -> None: ...

    @requires(lambda self, amount: self.tx_open == 0 and amount > 0)
    @ensures(
        lambda self, old_self: (
            self.tx_open == 0
            and self.ledger == old_self.ledger
            and self.http_calls == old_self.http_calls + 1
        )
    )
    def notify_webhook(self, amount: int) -> None: ...


class ChargeRequest(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    account: int = Field(gt=0)
    amount: int = Field(gt=0)


class ChargeResponse(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    available: int = Field(ge=0)
    approved: int = Field(ge=0, le=1)


class Repo(Protocol):
    reads: int

    @requires(lambda account: account > 0)
    @ensures(lambda self, old_self: self.reads == old_self.reads + 1)
    @ensures(lambda result: result is None or result >= 0)
    def get_balance(self, account: int) -> int | None: ...


class Order(Protocol):
    # DRAFT=0, CONFIRMED=1, PAID=2, CANCELLED=3
    status: int
    amount: int

    @requires(lambda self: self.status == 0 and self.amount > 0)
    @ensures(lambda self, old_self: self.status == 1 and self.amount == old_self.amount)
    def confirm(self) -> None: ...

    @requires(lambda self: self.status == 1 and self.amount > 0)
    @ensures(
        lambda self, old_self, result: (
            self.status == 2
            and self.amount == old_self.amount
            and result == self.amount
        )
    )
    def pay(self) -> int: ...


@verified
@requires(lambda port, amount: port.tx_open == 0 and 0 < amount <= port.ledger)
@ensures(
    lambda port, old_port, amount, result: (
        port.tx_open == 0
        and port.ledger == old_port.ledger - amount
        and result == port.ledger
        and port.http_calls == old_port.http_calls + 1
    )
)
def settle_and_notify(port: Settlement, amount: int) -> int:
    port.begin_tx()
    port.record_debit(amount)
    port.commit_tx()
    port.notify_webhook(amount)
    return port.ledger


@verified
@requires(lambda balance, amount: balance >= amount)
@ensures(lambda balance, amount, result: result == balance - amount)
def available_after(
    balance: Annotated[int, Field(ge=0)], amount: Annotated[int, Field(gt=0)]
) -> Annotated[int, Field(ge=0)]:
    return balance - amount


@verified
@ensures(lambda repo, old_repo: repo.reads == old_repo.reads + 1)
def charge(request: ChargeRequest, repo: Repo) -> ChargeResponse:
    balance = repo.get_balance(request.account)
    if balance is None:
        return ChargeResponse(available=0, approved=0)
    if balance < request.amount:
        return ChargeResponse(available=balance, approved=0)
    left = available_after(balance, request.amount)
    return ChargeResponse(available=left, approved=1)


@verified
@requires(lambda order: order.status == 0 and order.amount > 0)
@ensures(
    lambda order, old_order, result: (
        order.status == 2
        and order.amount == old_order.amount
        and result == order.amount
    )
)
def pay_order(order: Order) -> int:
    order.confirm()
    paid = order.pay()
    return paid
