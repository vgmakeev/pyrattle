"""Closed, homogeneous Literal domains and plain stdlib enumeration classes."""

import ast
from dataclasses import dataclass
from typing import override

from ..schemas import reject
from . import Model


@dataclass(frozen=True)
class Tags(Model):
    members: tuple[str | int, ...]

    @override
    def encode(self, value, namespace):
        if self.name != "Literal":
            cls = namespace[self.name]
            if type(value) is not cls or value is not cls[value.name]:
                raise TypeError("expected an exact enum member")
            value = value.name
        if type(value) is not type(self.members[0]):
            raise TypeError("wrong tag type")
        return self.members.index(value)


def choices(node: ast.Subscript):
    nodes = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
    values = tuple(ast.literal_eval(n) for n in nodes)
    if (
        not values
        or type(values[0]) not in (str, int)
        or any(type(v) is not type(values[0]) for v in values)
        or len(set(values)) != len(values)
    ):
        reject(node, "expected distinct Literal strings or integers")
    return Tags("Literal", 0, len(values) - 1, values)


def enumeration(node: ast.ClassDef, base: str):
    if node.decorator_list or node.keywords or node.type_params:
        reject(node, "expected a plain enum definition")
    names = []
    values = set()
    for stmt in node.body:
        match stmt:
            case ast.Assign(targets=[ast.Name(id=name)], value=expr) if (
                not name.startswith("_")
            ):
                value = ast.literal_eval(expr)
                if (
                    type(value) not in (str, int)
                    or base == "IntEnum"
                    and type(value) is not int
                    or base == "StrEnum"
                    and type(value) is not str
                    or name in names
                    or value in values
                ):
                    reject(stmt, "expected distinct, correctly typed enum members")
                names.append(name)
                values.add(value)
            case _:
                reject(stmt, "only literal enum members are supported")
    return Tags(node.name, 0, len(names) - 1, tuple(names))


def exhaustive(cases, domain):
    """The old integer matcher needs a default arm, even for a finite domain."""
    if not isinstance(domain, Tags):
        return
    covered = set()
    for case in cases:
        if case.guard:
            continue
        pattern = case.pattern
        parts = pattern.patterns if isinstance(pattern, ast.MatchOr) else [pattern]
        for part in parts:
            if not isinstance(part, ast.MatchValue) or not isinstance(
                part.value, ast.Constant
            ):
                return
            covered.add(part.value.value)
    if not cases[-1].guard and covered == set(range(len(domain.members))):
        cases[-1].pattern = ast.copy_location(ast.MatchAs(), cases[-1].pattern)
