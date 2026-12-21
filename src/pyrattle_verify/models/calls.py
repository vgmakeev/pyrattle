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
    boolean: bool = False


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
        if not isinstance(call, ast.Call):
            return None
        if isinstance(call.func, ast.Name):
            sig = self.registry.helpers.get(call.func.id)
        elif isinstance(call.func, ast.Attribute) and isinstance(
            call.func.value, ast.Name
        ):
            owner = self.bindings.get(call.func.value.id)
            sig = self.registry.methods.get((owner, call.func.attr))
        else:
            return None
        if sig is None:
            return None
        if call.keywords or len(call.args) != len(sig.params):
            reject(call, "expected positional arguments")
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
                reject(stmt, "bind call results to fresh names")
            if kind := sig.records.get("result"):
                self.bindings[dest] = self.local_records[dest] = kind
                for field in self.registry.fields[kind]:
                    lower.slots[f"{dest}.{field}"] = sig.boundary.slots.get(
                        "result." + field
                    )
            elif sig.boolean:
                from .text import FLAG

                lower.slots[dest] = FLAG
            else:
                lower.slots[dest] = sig.boundary.slots.get("result")
        return stmt, tail


def stage_calls(tree, external):
    """Name nested, eager calls. Never lift through a lazy expression or loop test."""
    from itertools import count

    serial = count()
    local = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    helpers = local | external.keys()

    def block(body, owner):
        for stmt in body:
            if isinstance(stmt, ast.If):
                stmt.body = list(block(stmt.body, owner))
                stmt.orelse = list(block(stmt.orelse, owner))
            if isinstance(stmt, (ast.Assign, ast.Return)) and isinstance(
                stmt.value, ast.Call
            ):
                expr = stmt.value
                if isinstance(expr.func, (ast.Name, ast.Attribute)):
                    for i, arg in enumerate(expr.args):
                        if (
                            isinstance(arg, ast.Call)
                            and isinstance(arg.func, ast.Name)
                            and arg.func.id in helpers
                            and arg.func.id != owner
                        ):
                            if any(
                                not isinstance(v, (ast.Name, ast.Constant))
                                for v in expr.args[:i]
                            ):
                                reject(arg, "bind call arguments in evaluation order")
                            temp = f"$arg{next(serial)}"
                            assignment = ast.copy_location(
                                ast.Assign([ast.Name(temp, ast.Store())], arg), arg
                            )
                            yield from block([assignment], owner)
                            expr.args[i] = ast.copy_location(
                                ast.Name(temp, ast.Load()), arg
                            )
            yield stmt

    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef):
            fn.body = list(block(fn.body, fn.name))
    ast.fix_missing_locations(tree)
