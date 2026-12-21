from contextlib import AbstractContextManager
from dataclasses import dataclass
from typing import Protocol

from pyrattle_verify import context, ensures, requires, verified


@dataclass(frozen=True)
class Entry:
    amount: int


class Ledger(Protocol):
    phase: int
    balance: int

    @requires(lambda self: self.phase == 0)
    @ensures(lambda self: self.phase == 1)
    @ensures(lambda self, old_self: self.balance == old_self.balance)
    def begin(self) -> None: ...

    @requires(lambda self: self.phase == 1)
    @requires(lambda amount: amount > 0)
    @ensures(lambda self: self.phase == 1)
    @ensures(lambda self, old_self, amount: self.balance == old_self.balance + amount)
    def credit(self, amount: int) -> None: ...

    @requires(lambda self: self.phase == 1)
    @ensures(lambda self: self.phase == 2)
    @ensures(lambda self, old_self: self.balance == old_self.balance)
    def commit(self) -> None: ...

    @requires(lambda self: self.phase == 1)
    @ensures(lambda self: self.phase == 0)
    def rollback(self) -> None: ...

    @context(enter="begin", commit="commit", rollback="rollback")
    def transaction(self) -> AbstractContextManager[None]: ...


@verified
@requires(lambda ledger: ledger.phase == 0)
@requires(lambda entry: entry.amount > 0)
@ensures(lambda ledger, result: ledger.phase == 2 and result == 2)
@ensures(
    lambda ledger, old_ledger, entry: (
        ledger.balance == old_ledger.balance + entry.amount
    )
)
def post_entry(ledger: Ledger, entry: Entry) -> int:
    with ledger.transaction():
        ledger.credit(entry.amount)
    return 2
