"""Calendar ordinals and signed microseconds, including pre-epoch timestamps."""

import ast
from dataclasses import dataclass
from datetime import UTC, date, datetime, timedelta
from typing import override

from ..schemas import reject
from . import Model

DAY = 86_400_000_000
EPOCH = date(1970, 1, 1).toordinal()
UNITS = {"days": DAY, "seconds": 1_000_000, "microseconds": 1}


def micros(value: timedelta):
    return value.days * DAY + value.seconds * 1_000_000 + value.microseconds


@dataclass(frozen=True)
class Temporal(Model):
    kind: type

    @override
    def encode(self, value, namespace):
        if type(value) is not self.kind:
            raise TypeError("expected exact temporal type")
        if isinstance(value, datetime):
            if value.tzinfo is not UTC:
                raise TypeError("expected timezone.utc")
            return micros(value - datetime(1970, 1, 1, tzinfo=UTC))
        if isinstance(value, date):
            return value.toordinal()
        return micros(value)


DATE = Temporal("date", 1, date.max.toordinal(), date)
TIME = Temporal(
    "datetime",
    (1 - EPOCH) * DAY,
    (date.max.toordinal() + 1 - EPOCH) * DAY - 1,
    datetime,
)
DELTA = Temporal("timedelta", micros(timedelta.min), micros(timedelta.max), timedelta)
TYPES = {model.name: model for model in (DATE, TIME, DELTA)}


def utc_name(node):
    match node:
        case ast.Attribute(value=ast.Name(id="timezone"), attr="utc"):
            return "timezone"
        case ast.Name(id="UTC"):
            return "UTC"
        case _:
            return None


def utc_guard(test, fields, imports):
    # A validated timestamp is UTC by construction. Preserve the validator's
    # raise branch for schema syntax checks, with an impossible condition.
    match test:
        case ast.Compare(
            left=ast.Attribute(
                value=ast.Attribute(value=ast.Name(id="self"), attr=key), attr="tzinfo"
            ),
            ops=[ast.IsNot()],
            comparators=[zone],
        ) if fields.get(key) == TIME and utc_name(zone) in imports:
            return ast.copy_location(
                ast.Compare(ast.Constant(0), [ast.NotEq()], [ast.Constant(0)]), test
            )
        case _:
            return None


def literal(node: ast.Call, model: Temporal, imports):
    args = [ast.literal_eval(arg) for arg in node.args]
    if any(type(arg) is not int for arg in args):
        reject(node, "expected integer calendar components")
    if not 3 <= len(args) <= (3 if model == DATE else 7):
        reject(node, "expected year, month, day and optional time")
    if model == DATE and not node.keywords:
        return date(*args).toordinal()
    match node.keywords:
        case [ast.keyword(arg="tzinfo", value=zone)] if (
            model == TIME and utc_name(zone) in imports
        ):
            return TIME.encode(datetime(*args, tzinfo=UTC), {})
        case _:
            reject(node, "expected a UTC calendar literal")
