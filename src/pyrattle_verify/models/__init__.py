"""Typed projections into the integer IR. No application imports or evaluation."""

import ast
from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from ..schemas import Layout


@dataclass(frozen=True)
class Model:
    """One unit of measurement, its closed integer domain and its boundary map."""

    name: str
    low: int
    high: int

    def encode(self, value: object, namespace: dict[str, object]) -> int:
        raise NotImplementedError


@dataclass
class Boundary:
    slots: dict[str, Model]
    product: bool = False
    decimal_context: bool = False

    def install(self, info: "Layout", line: int, requires, ensures):
        from .. import python_ir as ir
        from ..schemas import Column

        info.boundary = self
        info.model_wp = True
        for key, model in self.slots.items():
            bounds = ((ast.GtE, model.low), (ast.LtE, model.high))
            owner, dot, field = key.partition(".")
            if dot:
                if owner == "result":
                    info.result_fields[field] = Column(bounds)
                else:
                    info.columns[key] = Column(bounds)
                continue
            predicates = ensures if key == "result" else requires
            predicates.append(
                ir.Predicate(
                    frozenset([key]),
                    tuple(ir.Compare(ir.Read(key, line), op, n) for op, n in bounds),
                    False,
                    line,
                )
            )

    def encode(self, key, value, namespace):
        model = self.slots.get(key)
        if model is None:
            if type(value) is not int:
                raise TypeError(f"{key} must be an exact integer")
            return value
        try:
            tag = model.encode(value, namespace)
            if not model.low <= tag <= model.high:
                raise ValueError("outside projected domain")
            return tag
        except (ValueError, TypeError) as exc:
            raise TypeError(f"{key} must be a valid {model.name}: {exc}") from exc

    def guard(self, key, value, namespace):
        for slot in self.slots:
            owner, dot, field = slot.partition(".")
            if key != owner:
                continue
            item = getattr(value, field, None) if dot else value
            self.encode(slot, item, namespace)
        return key in self.slots

    def context(self):
        from contextlib import nullcontext

        from .decimal import Fixed, exact_context

        return (
            exact_context()
            if self.decimal_context
            or any(isinstance(m, Fixed) for m in self.slots.values())
            else nullcontext()
        )


def project(tree: ast.Module) -> dict[str, Boundary]:
    from .lowering import Registry

    return Registry().project(tree)
