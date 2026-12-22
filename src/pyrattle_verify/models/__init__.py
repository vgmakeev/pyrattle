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

    def bounds(self):
        return ((ast.GtE, self.low), (ast.LtE, self.high))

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
        from .text import Text

        info.boundary = self
        info.model_wp = True
        for key, model in self.slots.items():
            bounds = model.bounds()
            owner, dot, field = key.partition(".")
            if isinstance(model, Text) and (claims := model.lengths(key, line)):
                target = ensures if owner == "result" else requires
                target.append(ir.Predicate(frozenset([owner]), claims, False, line))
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
            if not all(
                (tag >= n if op is ast.GtE else tag <= n) for op, n in model.bounds()
            ):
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

    @property
    def uses_decimal(self) -> bool:
        from .decimal import Fixed

        return self.decimal_context or any(
            isinstance(m, Fixed) for m in self.slots.values()
        )

    def context(self):
        from contextlib import nullcontext

        from .decimal import exact_context

        return exact_context() if self.uses_decimal else nullcontext()


def project(
    tree: ast.Module, *, skip=(), projected=None, external=None
) -> dict[str, Boundary]:
    from .lowering import Registry

    registry = Registry()
    result = registry.project(tree, skip=skip, external=external)
    if projected is not None:
        projected.update(registry.records)
    return result
