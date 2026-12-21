"""Generate a three-file project without downloads or optional dependencies."""

from pathlib import Path
from shlex import quote
from tempfile import TemporaryDirectory

_CONFIG = """[tool.pyrattle]
include = ["checkout.py"]
strict = true
wp_only = true
cache = false
"""

_CHECKOUT = """from dataclasses import dataclass
from typing import Protocol

from pyrattle_verify import ensures, requires, verified


@dataclass(frozen=True)
class Order:
    amount: int

    def __post_init__(self) -> None:
        if self.amount <= 0:
            raise ValueError("Expected a positive amount")


@dataclass(frozen=True)
class Receipt:
    amount: int


class Port(Protocol):
    tx_open: int

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self: self.tx_open == 0)
    def commit(self) -> None: ...

    @requires(lambda self, amount: self.tx_open == 0 and amount > 0)
    @ensures(lambda self: self.tx_open == 0)
    def notify(self, amount: int) -> None: ...


@verified
@requires(lambda db: db.tx_open == 1)
@ensures(lambda db, order, result: db.tx_open == 0 and result.amount == order.amount)
def settle(db: Port, order: Order) -> Receipt:
    db.commit()
    db.notify(order.amount)
    return Receipt(amount=order.amount)
"""

_TEST = """import unittest

from checkout import Order, Receipt, settle


class Adapter:
    def __init__(self) -> None:
        self.tx_open = 1
        self.events: list[str] = []

    def commit(self) -> None:
        self.tx_open = 0
        self.events.append("commit")

    def notify(self, amount: int) -> None:
        self.events.append(f"notify {amount}")


class CheckoutTest(unittest.TestCase):
    def test_commit_before_notification(self) -> None:
        db = Adapter()
        self.assertEqual(settle(db, Order(7)), Receipt(7))
        self.assertEqual(db.tx_open, 0)
        self.assertEqual(db.events, ["commit", "notify 7"])


if __name__ == "__main__":
    unittest.main()
"""


def create(out: Path, force: bool) -> None:
    files = {
        "pyproject.toml": _CONFIG,
        "checkout.py": _CHECKOUT,
        "test_checkout.py": _TEST,
    }
    out.mkdir(parents=True, exist_ok=True)
    for name in files:
        dest = out / name
        if dest.is_symlink() or (dest.exists() and not dest.is_file()):
            raise FileExistsError(f"Refusing to replace {dest}")
        if dest.exists() and not force:
            raise FileExistsError(
                f"{dest} already exists. Use --force to replace demo files."
            )
    with TemporaryDirectory(dir=out) as tmp:
        for name, text in files.items():
            (Path(tmp) / name).write_text(text, encoding="utf-8")
        for name in files:
            (Path(tmp) / name).replace(out / name)
    project = quote(str(out.resolve()))
    checkout = quote(str(out.resolve() / "checkout.py"))
    print(
        f"Created {out}. Expect a successful check, a rejected copy without commit, "
        "and an audit finding that notify can be omitted."
    )
    print(f"pyrattle check {project} --no-cache")
    print(
        f"""broken=$(mktemp -d) && sed '/db[.]commit()/d' {checkout} > "$broken/checkout.py" && pyrattle check "$broken/checkout.py" --wp-only"""
    )
    print(f"pyrattle audit {checkout} --json")
