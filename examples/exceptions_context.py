from contextlib import AbstractContextManager
from typing import Protocol

from pyrattle_verify import context, ensures, requires, verified


class Cancelled(Exception):
    pass


class Session(Protocol):
    tx_open: int
    committed: int

    @requires(lambda self: self.tx_open == 0)
    @ensures(
        lambda self, old_self: (
            self.tx_open == 1 and self.committed == old_self.committed
        )
    )
    def begin(self) -> None: ...

    @requires(lambda self: self.tx_open == 1)
    @ensures(
        lambda self, old_self: (
            self.tx_open == 0 and self.committed == old_self.committed + 1
        )
    )
    def commit(self) -> None: ...

    @requires(lambda self: self.tx_open == 1)
    @ensures(
        lambda self, old_self: (
            self.tx_open == 0 and self.committed == old_self.committed
        )
    )
    def rollback(self) -> None: ...

    @context(enter="begin", commit="commit", rollback="rollback")
    def transaction(self) -> AbstractContextManager[None]: ...


@verified
@requires(lambda db: db.tx_open == 0)
@ensures(
    lambda db, old_db, result: (
        db.tx_open == 0 and db.committed == old_db.committed + result
    )
)
def explicit_cleanup(db: Session, amount: int) -> int:
    db.begin()
    try:
        if amount <= 0:
            raise Cancelled("invalid amount")
        db.commit()
    except Cancelled:
        db.rollback()
        return 0
    return 1


@verified
@requires(lambda db: db.tx_open == 0)
@ensures(
    lambda db, old_db, result: (
        db.tx_open == 0 and db.committed == old_db.committed + result
    )
)
def managed_cleanup(db: Session, amount: int) -> int:
    try:
        with db.transaction():
            if amount <= 0:
                raise Cancelled("invalid amount")
    except Cancelled:
        return 0
    return 1


@verified
@requires(lambda db: db.tx_open == 0)
@ensures(lambda db, old_db: db.tx_open == 0 and db.committed == old_db.committed + 1)
@ensures(lambda result: result == 1)
def commit_on_return(db: Session) -> int:
    with db.transaction():
        return db.tx_open
