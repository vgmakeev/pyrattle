"""Decode abstract tactic counterexamples emitted by AnTT `omega` and `grind`.

These values come from AnTT's arithmetic / equality decision procedures when a
WP obligation is refused. They are surfaced strictly as *abstract* diagnostic
witnesses on `status == "unknown"` reports — never as verified counterexamples
or proof-rule changes.
"""

from __future__ import annotations

import re
from datetime import UTC, date, datetime, timedelta
from decimal import Decimal
from typing import Any

from .models import Boundary, Model
from .models.binary import Binary
from .models.decimal import Fixed
from .models.enums import Tags
from .models.temporal import DATE, DELTA, TIME, Temporal
from .models.text import Flag, Text
from .primitives import RADIX

_OMEGA_RE = re.compile(r"TacticRefused:\s*`omega`")
_GRIND_RE = re.compile(r"NoProofFound:\s*`grind`")
_ASKS_FOR_RE = re.compile(r"where it asks for `([^`]+)`")
_AT_SECTION_RE = re.compile(r"\bat\s+(.*?)(?:\.\s+By\b|\.\s+It read\b|;\s+list\b|$)", re.DOTALL)
_ATOM_RE = re.compile(r"`(up|down)\s+x(\d+)`\s*=\s*`?(\d+)`?")
_VAR_REF_RE = re.compile(r"\bx(\d+)\b")
_OF_NAT_RE = re.compile(r"\bof_nat\s+(\d+)\b")


def _decode_value(raw: int, model: Model | None) -> int | bool | str | None:
    """Project an AnTT integer back into a readable Python representation."""
    if model is None:
        return raw
    if isinstance(model, Fixed):
        value = Decimal(raw) / Decimal(10**model.scale)
        return f"Decimal('{value:.{model.scale}f}')"
    if isinstance(model, Temporal):
        if model == DATE:
            if not 1 <= raw <= date.max.toordinal():
                return None
            return f"date.fromisoformat('{date.fromordinal(raw).isoformat()}')"
        if model == TIME:
            if not model.low <= raw <= model.high:
                return None
            dt = datetime(1970, 1, 1, tzinfo=UTC) + timedelta(microseconds=raw)
            return f"datetime.fromisoformat('{dt.isoformat()}')"
        if model == DELTA:
            if not model.low <= raw <= model.high:
                return None
            return repr(timedelta(microseconds=raw))
    if isinstance(model, Tags):
        if not 0 <= raw < len(model.members):
            return None
        member = model.members[raw]
        return repr(member) if model.name == "Literal" else f"{model.name}.{member}"
    if isinstance(model, Flag):
        return bool(raw) if raw in (0, 1) else None
    if isinstance(model, Binary):
        if raw < 0:
            return None
        length = raw % RADIX
        if length > 32:
            return f"<bytes len={length}>"
        payload = raw // RADIX
        if payload.bit_length() > length * 8:
            return None
        return repr(payload.to_bytes(length, "little"))
    if isinstance(model, Text):
        if raw < 0:
            return None
        length = raw % RADIX
        if length > 32:
            return f"<str len={length}>"
        payload = raw // RADIX
        if payload.bit_length() > length * 32:
            return None
        try:
            return repr(payload.to_bytes(length * 4, "big").decode("utf-32-be", "surrogatepass"))
        except UnicodeDecodeError:
            return f"<str len={length}>"
    return raw


def _format_obligation(expr: str, names: list[str]) -> str:
    """Translate a short AnTT goal fragment like `x0 ≡ of_nat 0` into Python names."""
    text = _OF_NAT_RE.sub(r"\1", expr)

    def _replace_var(match: re.Match[str]) -> str:
        idx = int(match.group(1))
        return names[idx] if 0 <= idx < len(names) else match.group(0)

    text = _VAR_REF_RE.sub(_replace_var, text)
    for src, dst in (("≡", "=="), ("≢", "!="), ("≤", "<="), ("≥", ">=")):
        text = text.replace(src, dst)
    return text.strip()


def extract_witness(
    reason: str, names: list[str], boundary: Boundary | None = None
) -> dict[str, Any] | None:
    """Extract readable abstract witness data from an AnTT `omega`/`grind` refusal."""
    if _OMEGA_RE.search(reason):
        tactic = "omega"
    elif _GRIND_RE.search(reason):
        tactic = "grind"
    else:
        return None

    obligation: str | None = None
    if asks := _ASKS_FOR_RE.search(reason):
        obligation = _format_obligation(str(asks.group(1)), names)

    at_match = _AT_SECTION_RE.search(reason)
    at_section = str(at_match.group(1)) if at_match else ""

    ups: dict[int, int] = {}
    downs: dict[int, int] = {}
    for kind, idx_text, val_text in _ATOM_RE.findall(at_section):
        idx = int(idx_text)
        val = int(val_text)
        if kind == "up":
            ups[idx] = val
        else:
            downs[idx] = val

    mentioned: set[int] = set(ups) | set(downs)
    if tactic == "omega" and "and 0 for every other atom" in at_section:
        # Include parameters that actually appear in the failing goal/atoms
        # prefix (before `It read ...`), since omega assigns unmentioned atoms 0.
        prefix = reason.split("It read ", 1)[0]
        for idx_text in _VAR_REF_RE.findall(prefix):
            idx = int(idx_text)
            if 0 <= idx < len(names):
                mentioned.add(idx)

    slots = boundary.slots if boundary is not None else {}
    values: dict[str, int | bool | str] = {}
    for idx in sorted(mentioned):
        if not 0 <= idx < len(names):
            continue
        param = names[idx]
        raw = ups.get(idx, 0) - downs.get(idx, 0)
        decoded = _decode_value(raw, slots.get(param))
        if decoded is not None:
            values[param] = decoded

    if not values and obligation is None:
        return None

    witness: dict[str, Any] = {
        "tactic": tactic,
        "abstract": True,
        "values": values,
    }
    if obligation is not None:
        witness["obligation"] = obligation
    return witness
