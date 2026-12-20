"""The introductory program must prove, and an early webhook must fail."""

import runpy
from pathlib import Path

import pytest
from pydantic import ValidationError

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source


def checkout_source() -> str:
    readme = (Path(__file__).resolve().parents[1] / "README.md").read_text()
    return readme.split("```python\n", 1)[1].split("\n```", 1)[0]


def test_readme_checkout():
    example = checkout_source()
    good, _ = check_source(example, wp_only=True, z3_mode="off")
    assert good["status"] == "proven", good
    assert good["wp_checked"] == ["settle"]
    early = example.replace("    db.commit()\n", "")
    assert early != example
    bad, _ = check_source(early, wp_only=True, z3_mode="off")
    assert bad["status"] == "unknown", bad
    assert any(
        d["kind"] == "wp_obligation" and d["function"] == "settle"
        for d in bad["diagnostics"]
    )


def test_readme_runtime(tmp_path):
    file = tmp_path / "checkout.py"
    file.write_text(checkout_source())
    module = runpy.run_path(str(file))

    class Adapter:
        tx_open = 1

        def __init__(self, closes: bool):
            self.closes = closes
            self.notifications: list[int] = []

        def commit(self) -> None:
            if self.closes:
                self.tx_open = 0

        def notify(self, amount: int) -> None:
            self.notifications.append(amount)

    with pytest.raises(ValidationError):
        module["Order"](amount="7")
    order = module["Order"](amount=7)
    db = Adapter(True)
    assert module["settle"](db, order).amount == 7
    assert db.tx_open == 0 and db.notifications == [7]
    broken = Adapter(False)
    with pytest.raises(ContractError):
        module["settle"](broken, order)
    assert not broken.notifications
