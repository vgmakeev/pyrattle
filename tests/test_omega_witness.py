"""Tests for decoding abstract AnTT `omega`/`grind` witnesses into Python values."""

from __future__ import annotations

from datetime import date, timedelta
from pathlib import Path

from pyrattle_verify.backend import check_source
from pyrattle_verify.cli import display
from pyrattle_verify.models import Boundary
from pyrattle_verify.models.binary import BINARY
from pyrattle_verify.models.decimal import LIMIT, Fixed
from pyrattle_verify.models.enums import Tags
from pyrattle_verify.models.temporal import DATE, DELTA
from pyrattle_verify.models.text import FLAG, TEXT
from pyrattle_verify.omega_witness import extract_witness

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def test_extract_witness_decodes_layer2_models_and_negative_values() -> None:
    boundary = Boundary(
        slots={
            "amount": Fixed("Decimal", -LIMIT, LIMIT, 2),
            "day": DATE,
            "span": DELTA,
            "stage": Tags("Stage", 0, 1, ("DRAFT", "PAID")),
            "flag": FLAG,
            "label": TEXT,
            "raw": BINARY,
        }
    )
    day_ord = date(2026, 12, 21).toordinal()
    label_tag = TEXT.encode("ok", {})
    raw_tag = BINARY.encode(b"\x00\x01", {})
    reason = (
        "10:20: TacticRefused: `omega`: the part `.out` of the goal does not follow. "
        "All of that holds, and the part fails, at "
        f"`down x0` = 125, `up x1` = {day_ord}, `up x2` = 1000000, "
        f"`up x3` = 1, `up x4` = 1, `up x5` = {label_tag}, `up x6` = {raw_tag}, "
        "`down x7` = 9, and 0 for every other atom. It read 10 hypotheses."
    )
    names = ["amount", "day", "span", "stage", "flag", "label", "raw", "delta"]
    witness = extract_witness(reason, names, boundary)
    assert witness == {
        "tactic": "omega",
        "abstract": True,
        "values": {
            "amount": "Decimal('-1.25')",
            "day": "date.fromisoformat('2026-12-21')",
            "span": repr(timedelta(seconds=1)),
            "stage": "Stage.PAID",
            "flag": True,
            "label": "'ok'",
            "raw": "b'\\x00\\x01'",
            "delta": -9,
        },
    }


def test_extract_witness_skips_out_of_domain_unreferenced_date() -> None:
    boundary = Boundary(slots={"start": DATE, "end": DATE})
    reason = (
        "10:20: TacticRefused: `omega`: fails at `up x2` = 1000000000, "
        "and 0 for every other atom. It read 12 hypotheses."
    )
    witness = extract_witness(reason, ["start", "end", "days"], boundary)
    assert witness == {
        "tactic": "omega",
        "abstract": True,
        "values": {"days": 1000000000},
    }


def test_end_to_end_zero_z3_antt_witnesses_and_cli_display(capsys) -> None:
    # 1. Decimal upper-bound overflow caught by AnTT omega without Z3
    decimal_overflow = """from decimal import Decimal
from typing import Annotated
from pydantic import Field
from pyrattle_verify import ensures, requires, verified

@verified
@requires(lambda amount, discount: Decimal("0.00") <= discount <= amount)
@ensures(lambda amount, discount, result: result + discount == amount + Decimal("0.04"))
def charge(
    amount: Annotated[Decimal, Field(decimal_places=2)],
    discount: Annotated[Decimal, Field(decimal_places=2)],
) -> Annotated[Decimal, Field(decimal_places=2, ge=0)]:
    return amount - discount + Decimal("0.04")
"""
    rep, _ = check_source(decimal_overflow, wp_only=True, z3_mode="off")
    assert rep["status"] == "unknown"
    assert rep["z3"] is False
    witness = rep["antt_witness"]
    assert witness["tactic"] == "omega"
    assert witness["abstract"] is True
    assert witness["values"]["amount"] == "Decimal('9999999999999999.96')"
    assert witness["values"]["discount"] == "Decimal('0.00')"
    assert rep["diagnostics"][0]["antt_witness"] == witness

    display(Path("charge.py"), rep)
    out = capsys.readouterr().out
    assert "charge proof obligation refused by AnTT omega" in out
    assert "amount = Decimal('9999999999999999.96')" in out
    assert "Prim.Native.Nat" not in out

    # 2. Missing commit before notify caught by AnTT grind with decoded obligation
    readme = (Path(__file__).resolve().parents[1] / "README.md").read_text()
    checkout = readme.split("```python\n", 1)[1].split("\n```", 1)[0]
    early = checkout.replace("    db.commit()\n", "")
    rep_tx, _ = check_source(early, wp_only=True, z3_mode="off")
    assert rep_tx["status"] == "unknown"
    assert rep_tx["antt_witness"]["tactic"] == "grind"
    assert rep_tx["antt_witness"]["obligation"] == "db.tx_open == 0"
    assert rep_tx["antt_witness"]["values"]["order.amount"] == 1

    display(Path("checkout.py"), rep_tx)
    out_tx = capsys.readouterr().out
    assert "settle failed obligation `db.tx_open == 0` (AnTT grind)" in out_tx
    assert "order.amount = 1" in out_tx

    # 3. Calendar timedelta overflow caught by AnTT omega without Z3
    bad_time = (EXAMPLES / "temporal.py").read_text().replace(
        "0 <= days <= (date.max - window.end).days", "days >= 0"
    )
    rep_time, _ = check_source(bad_time, wp_only=True, z3_mode="off")
    assert rep_time["status"] == "unknown"
    assert rep_time["antt_witness"]["values"]["days"] == 1000000000
