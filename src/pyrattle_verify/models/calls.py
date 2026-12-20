"""Typed Protocol call sites. Expand record fields in schema order at the IR boundary."""

import ast
from dataclasses import dataclass

from ..schemas import reject
from . import Boundary


@dataclass
class Signature:
    params: list[str]
    records: dict[str, str]
    boundary: Boundary


class Calls:
    def __init__(self, registry, bindings):
        self.registry = registry
        self.bindings = bindings.copy()
        self.local_records: dict[str, str] = {}
        self.serial = 0

    def field(self, owner, attr):
        if owner in self.local_records:
            return ast.Name(f"{owner}.{attr}", ast.Load())
        return ast.Attribute(ast.Name(owner, ast.Load()), attr, ast.Load())

    def expand(self, stmt, lower):
        """Return a single call followed by an optional read of its result."""
        match stmt:
            case ast.Return(value=ast.Name(id=key)) if key in self.local_records:
                kind = self.local_records[key]
                if self.bindings.get("result") != kind:
                    reject(stmt, "incompatible record result")
                stmt.value = ast.copy_location(
                    ast.Call(
                        ast.Name(kind, ast.Load()),
                        [],
                        [
                            ast.keyword(k, self.field(key, k))
                            for k in self.registry.fields[kind]
                        ],
                    ),
                    stmt,
                )
                return None
            case ast.Expr(value=call) | ast.Return(value=call):
                dest = None
            case ast.Assign(targets=[ast.Name(id=dest)], value=call):
                pass
            case _:
                return None
        if not (
            isinstance(call, ast.Call)
            and isinstance(call.func, ast.Attribute)
            and isinstance(call.func.value, ast.Name)
        ):
            return None
        owner = self.bindings.get(call.func.value.id)
        sig = self.registry.methods.get((owner, call.func.attr))
        if sig is None:
            return None
        if call.keywords or len(call.args) != len(sig.params):
            reject(call, "expected positional Protocol arguments")
        args = []
        for key, value in zip(sig.params, call.args, strict=True):
            if kind := sig.records.get(key):
                if (
                    not isinstance(value, ast.Name)
                    or self.bindings.get(value.id) != kind
                ):
                    reject(value, "pass a named record of the declared type")
                args.extend(
                    ast.copy_location(self.field(value.id, k), value)
                    for k in self.registry.fields[kind]
                )
            else:
                args.append(lower.expect(value, sig.boundary.slots.get(key)))
        call.args = args
        tail = []
        if isinstance(stmt, ast.Return):
            self.serial += 1
            dest = f"$reply{self.serial}"
            tail = [ast.copy_location(ast.Return(ast.Name(dest, ast.Load())), stmt)]
            stmt = ast.copy_location(
                ast.Assign([ast.Name(dest, ast.Store())], call), stmt
            )
        if dest is not None:
            if dest in self.bindings or dest in lower.slots:
                reject(stmt, "bind Protocol results to fresh names")
            if kind := sig.records.get("result"):
                self.bindings[dest] = self.local_records[dest] = kind
                for field in self.registry.fields[kind]:
                    lower.slots[f"{dest}.{field}"] = sig.boundary.slots.get(
                        "result." + field
                    )
            else:
                lower.slots[dest] = sig.boundary.slots.get("result")
        return stmt, tail
