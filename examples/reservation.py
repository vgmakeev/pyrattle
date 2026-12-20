"""A small SQLite adapter for a single SKU. Only examples.stock is proved."""

import sqlite3
from contextlib import closing

from examples.stock import reserve


def save(db: sqlite3.Connection, stock: int, revision: int, quantity: int) -> bool:
    """Apply a snapshot once. The caller owns the transaction and retries."""
    if any(type(n) is not int for n in (stock, revision, quantity)):
        raise TypeError("Expected integer stock, revision and quantity")
    remaining = reserve(stock, quantity)
    updated = db.execute(
        "UPDATE inventory SET stock = ?, revision = revision + 1 "
        "WHERE id = 1 AND stock = ? AND revision = ?",
        (remaining, stock, revision),
    )
    return updated.rowcount == 1


def demo() -> tuple[bool, bool, int]:
    with closing(sqlite3.connect(":memory:")) as db, db:
        db.execute(
            "CREATE TABLE inventory (id INTEGER PRIMARY KEY, "
            "stock INTEGER NOT NULL CHECK (stock >= 0), revision INTEGER NOT NULL)"
        )
        db.execute("INSERT INTO inventory VALUES (1, 10, 0)")
        stock, revision = db.execute("SELECT stock, revision FROM inventory").fetchone()
        first = save(db, stock, revision, 7)
        stale = save(db, stock, revision, 7)
        return (
            first,
            stale,
            int(db.execute("SELECT stock FROM inventory").fetchone()[0]),
        )


if __name__ == "__main__":
    print(demo())
