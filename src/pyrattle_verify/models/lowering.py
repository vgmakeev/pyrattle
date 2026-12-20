"""Erase units only after checking operand compatibility on a private syntax tree."""

import ast
from copy import deepcopy

from ..schemas import reject
from . import Boundary, Model, enums, temporal
from .decimal import LIMIT, Fixed, fixed
from .enums import Tags
from .temporal import DATE, DAY, DELTA, TIME, TYPES

ENUMS = {"Enum", "IntEnum", "StrEnum"}
IMPORTS = {
    "enum": ENUMS,
    "decimal": {"Decimal"},
    "datetime": {*TYPES, "timezone", "UTC"},
}


def name(node):
    return node.id if isinstance(node, ast.Name) else ""


def compatible(a, b):
    if isinstance(a, Fixed) and isinstance(b, Fixed):
        return a.scale == b.scale
    return a == b


class Registry:
    def __init__(self):
        self.imports: set[str] = set()
        self.enums: dict[str, Tags] = {}
        self.records: dict[str, dict[str, Model]] = {}

    def annotation(self, ann, value=None):
        key = name(ann)
        if key in self.enums:
            model = self.enums[key]
        elif key in TYPES and key in self.imports:
            model = TYPES[key]
        elif (
            isinstance(ann, ast.Subscript)
            and name(ann.value) == "Literal"
            and "Literal" in self.imports
        ):
            model = enums.choices(ann)
        else:
            if (
                isinstance(ann, ast.Subscript)
                and name(ann.value) == "Annotated"
                and isinstance(ann.slice, ast.Tuple)
                and len(ann.slice.elts) == 2
                and name(ann.slice.elts[0]) == "Decimal"
                and value is None
                and "Annotated" in self.imports
            ):
                value = ann.slice.elts[1]
            elif key != "Decimal":
                return None
            if value is None or not {"Field", "Decimal"} <= self.imports:
                reject(ann, "expected Decimal with explicit Field scale")
            return fixed(value)
        if value is not None:
            reject(value, "projected fields cannot have defaults")
        return model

    def record(self, node):
        fields = self.records[node.name] = {}
        for stmt in node.body:
            if (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and (model := self.annotation(stmt.annotation, stmt.value))
            ):
                fields[stmt.target.id] = model
                stmt.annotation = ast.copy_location(
                    ast.Name("int", ast.Load()), stmt.annotation
                )
                stmt.value = None
        if fields:
            expr = Lower(self, {"self." + k: v for k, v in fields.items()})
            for method in node.body:
                if isinstance(method, ast.FunctionDef):
                    for guard in method.body:
                        if isinstance(guard, ast.If):
                            guard.test = temporal.utc_guard(
                                guard.test, fields, self.imports
                            ) or expr.condition(guard.test)

    def function(self, fn) -> Boundary | None:
        slots = {}

        def erase(key, ann):
            if model := self.annotation(ann):
                slots[key] = model
                return ast.copy_location(ast.Name("int", ast.Load()), ann)
            for field, col in self.records.get(name(ann), {}).items():
                slots[f"{key}.{field}"] = col
            return ann

        for arg in fn.args.args:
            arg.annotation = erase(arg.arg, arg.annotation)
        fn.returns = erase("result", fn.returns)
        if not slots:
            return None
        protected = self.imports | self.enums.keys() | self.records.keys() | {"int"}
        for part in ast.walk(fn):
            if (
                isinstance(part, ast.Name)
                and isinstance(part.ctx, ast.Store)
                and part.id in protected
                or isinstance(part, ast.arg)
                and part.arg in protected
            ):
                reject(fn, "shadowed projection name")
        expr = Lower(self, slots.copy())
        for decorator in fn.decorator_list:
            if isinstance(decorator, ast.Call):
                for pred in decorator.args:
                    if isinstance(pred, ast.Lambda):
                        # A partial expression in a postcondition must be defined too.
                        expr.pending = [] if name(decorator.func) == "ensures" else None
                        pred.body = expr.condition(pred.body)
                        if expr.pending is not None and expr.pending:
                            safety = [item.test for item in expr.pending]
                            pred.body = ast.copy_location(
                                ast.BoolOp(ast.And(), [*safety, pred.body]), pred.body
                            )
                        expr.pending = None
        fn.body = expr.block(fn.body)
        return Boundary(slots, expr.product)

    def project(self, tree) -> dict[str, Boundary]:
        imports = [node for node in tree.body if isinstance(node, ast.ImportFrom)]
        # The original JSON handoff also models Literal fields. It owns
        # validation of raw bytes, which has a separate IR and proof rule.
        uses_literal = any(
            isinstance(n, ast.Subscript) and name(n.value) == "Literal"
            for n in ast.walk(tree)
        )
        if not any(n.module in IMPORTS for n in imports) and (
            not uses_literal
            or any(
                isinstance(n, ast.Attribute)
                and n.attr in {"model_validate_json", "model_validate"}
                for n in ast.walk(tree)
            )
        ):
            return {}
        output = []
        boundaries = {}
        phase = 0
        declared = set()
        for node in tree.body:
            if isinstance(node, ast.ImportFrom):
                if phase:
                    reject(node, "expected imports first")
                for alias in node.names:
                    if alias.name in self.imports or alias.asname or node.level:
                        reject(node, "unexpected projection import")
                    self.imports.add(alias.name)
                if node.module in IMPORTS:
                    if any(a.name not in IMPORTS[node.module] for a in node.names):
                        reject(node, "unknown projection import")
                    continue
            if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
                if node.name in declared | self.imports | {
                    "int",
                    "bool",
                    "list",
                    "len",
                    "Literal",
                }:
                    reject(node, "duplicate or shadowed binding")
                declared.add(node.name)
            if isinstance(node, ast.ClassDef):
                if phase > 1:
                    reject(node, "expected types before functions")
                phase = 1
                base = name(node.bases[0]) if len(node.bases) == 1 else ""
                if base in ENUMS & self.imports:
                    self.enums[node.name] = enums.enumeration(node, base)
                    continue
                self.record(node)
            if isinstance(node, ast.FunctionDef):
                phase = 2
                if boundary := self.function(node):
                    boundaries[node.name] = boundary
            output.append(node)
        tree.body = output
        ast.fix_missing_locations(tree)
        return boundaries


class Lower:
    def __init__(self, registry: Registry, slots):
        self.registry = registry
        self.slots = slots
        self.pending: list[ast.Assert] | None = None
        self.product = False
        scales = {m.scale for m in slots.values() if isinstance(m, Fixed)}
        if len(scales) > 1:
            raise ValueError("mixed Decimal scales require explicit conversion")
        self.money = Fixed("Decimal", -LIMIT, LIMIT, scales.pop()) if scales else None

    def require(self, node, test):
        if self.pending is None:
            reject(node, "use a checked local for potentially partial arithmetic")
        self.pending.append(ast.copy_location(ast.Assert(deepcopy(test)), node))

    def bounded(self, node, expr, model):
        if isinstance(expr, ast.Constant):
            if not model.low <= expr.value <= model.high:
                reject(node, f"{model.name} overflow")
        elif self.pending is not None or model != self.money:
            self.require(
                node,
                ast.Compare(
                    ast.Constant(model.low),
                    [ast.LtE(), ast.LtE()],
                    [expr, ast.Constant(model.high)],
                ),
            )
        return expr, model

    def duration(self, node):
        units = temporal.UNITS
        if len(node.args) > len(units):
            reject(node, "expected days, seconds, microseconds")
        args = dict(zip(units, node.args, strict=False))
        for kw in node.keywords:
            if kw.arg not in units or kw.arg in args:
                reject(node, "unsupported timedelta component")
            args[kw.arg] = kw.value
        total = 0
        parts = []
        for key, val in args.items():
            try:
                value = ast.literal_eval(val)
            except ValueError:
                parts.append(
                    ast.BinOp(
                        self.expect(val, None), ast.Mult(), ast.Constant(units[key])
                    )
                )
            else:
                if type(value) is not int:
                    reject(val, "expected integer duration")
                total += value * units[key]
        expr = ast.Constant(total)
        for part in parts:
            expr = ast.BinOp(expr, ast.Add(), part)
        return self.bounded(node, expr, DELTA)

    def days(self, expr):
        if isinstance(expr, ast.Constant):
            return ast.Constant(expr.value // DAY)
        if (
            isinstance(expr, ast.BinOp)
            and isinstance(expr.op, ast.Mult)
            and isinstance(expr.right, ast.Constant)
            and expr.right.value == DAY
        ):
            return expr.left
        if (
            isinstance(expr, ast.BinOp)
            and isinstance(expr.op, ast.Add)
            and isinstance(expr.left, ast.Constant)
            and expr.left.value == 0
        ):
            return self.days(expr.right)
        return ast.BinOp(expr, ast.FloorDiv(), ast.Constant(DAY))

    def binary(self, node):
        left, a = self.value(node.left)
        right, b = self.value(node.right)
        op = node.op
        expr = ast.BinOp(left, op, right)
        if a is None and b is None:
            return expr, None
        if isinstance(op, (ast.Add, ast.Sub)):
            if isinstance(a, Fixed) and compatible(a, b):
                return self.bounded(node, expr, self.money)
            if isinstance(op, ast.Sub) and a in (DATE, TIME) and a == b:
                if a == DATE:
                    expr = ast.BinOp(expr, ast.Mult(), ast.Constant(DAY))
                return expr, DELTA
            if a == DELTA and b in (DATE, TIME) and isinstance(op, ast.Add):
                left, right, a, b = right, left, b, a
            if a in (DATE, TIME, DELTA) and b == DELTA:
                return self.bounded(
                    node,
                    ast.BinOp(left, op, self.days(right) if a == DATE else right),
                    a,
                )
        if isinstance(op, ast.Mult) and (
            (isinstance(a, Fixed) and b is None) or (isinstance(b, Fixed) and a is None)
        ):
            if not isinstance(left, ast.Constant) and not isinstance(
                right, ast.Constant
            ):
                self.product = True
            return self.bounded(node, expr, self.money)
        if (
            isinstance(a, Fixed)
            and isinstance(op, (ast.Mod, ast.FloorDiv))
            and (compatible(a, b) or b is None)
        ):
            # Decimal truncates toward zero. Restrict to the Euclidean quadrant.
            self.require(node, ast.Compare(left, [ast.GtE()], [ast.Constant(0)]))
            if b is None:
                expr.right = ast.BinOp(right, ast.Mult(), ast.Constant(a.factor))
            if isinstance(op, ast.FloorDiv):
                expr = ast.BinOp(expr, ast.Mult(), ast.Constant(a.factor))
            return self.bounded(node, expr, self.money)
        reject(node, "incompatible units or unsupported arithmetic")

    def value(self, node, hint=None):
        if (
            isinstance(hint, Tags)
            and hint.name == "Literal"
            and isinstance(node, (ast.Constant, ast.UnaryOp))
        ):
            try:
                tag = hint.encode(ast.literal_eval(node), {})
            except (ValueError, TypeError):
                reject(node, "expected a declared Literal value")
            return ast.Constant(tag), hint
        match node:
            case ast.Name(id=key):
                return node, self.slots.get(key)
            case ast.Constant(value=v) if type(v) is int:
                return node, None
            case ast.Attribute(value=ast.Name(id=owner), attr=key) if (
                owner in self.registry.enums
            ):
                tags = self.registry.enums[owner]
                return ast.Constant(tags.members.index(key)), tags
            case ast.Attribute(
                value=ast.Name(id="date"), attr="min" | "max" as key
            ) if "date" in self.registry.imports:
                return ast.Constant(DATE.low if key == "min" else DATE.high), DATE
            case ast.Attribute(value=ast.Name(id=owner), attr=key) if (
                f"{owner}.{key}" in self.slots
            ):
                return node, self.slots[f"{owner}.{key}"]
            case ast.Attribute(
                value=base, attr="days" | "seconds" | "microseconds" as key
            ):
                duration = self.expect(base, DELTA)
                if key == "days":
                    return self.days(duration), None
                if key == "seconds":
                    day_part = ast.BinOp(duration, ast.Mod(), ast.Constant(DAY))
                    return ast.BinOp(
                        day_part, ast.FloorDiv(), ast.Constant(1_000_000)
                    ), None
                return ast.BinOp(duration, ast.Mod(), ast.Constant(1_000_000)), None
            case ast.Attribute():
                return node, None
            case ast.Call(func=ast.Name(id="Decimal")) if self.money:
                return ast.Constant(self.money.literal(node)), self.money
            case ast.Call(func=ast.Name(id="timedelta")) if (
                "timedelta" in self.registry.imports
            ):
                return self.duration(node)
            case ast.Call(func=ast.Name(id=key)) if (
                key in ("date", "datetime") and key in self.registry.imports
            ):
                model = TYPES[key]
                return ast.Constant(
                    temporal.literal(node, model, self.registry.imports)
                ), model
            case ast.Call(
                func=ast.Name(id="int"),
                args=[
                    ast.BinOp(
                        left=base, op=ast.Mult(), right=ast.Constant(value=factor)
                    )
                ],
                keywords=[],
            ) if self.money and type(factor) is int and factor == self.money.factor:
                return self.expect(base, self.money), None
            case ast.BinOp():
                return self.binary(node)
            case ast.UnaryOp(op=ast.USub(), operand=base):
                x, unit = self.value(base)
                if unit is None or isinstance(unit, Fixed):
                    return ast.UnaryOp(ast.USub(), x), unit
                if unit == DELTA:
                    return self.bounded(node, ast.UnaryOp(ast.USub(), x), DELTA)
            case _:
                reject(node, "unsupported expression in projected domain")

    def expect(self, node, model):
        value, actual = self.value(node, model)
        if not compatible(model, actual):
            reject(node, "incompatible projected types")
        return ast.copy_location(value, node)

    def condition(self, node):
        match node:
            case ast.BoolOp(values=parts):
                node.values = [self.condition(x) for x in parts]
            case ast.UnaryOp(op=ast.Not()):
                node.operand = self.condition(node.operand)
            case ast.Compare(
                left=ast.Name(id="result"),
                ops=[ast.Eq()],
                comparators=[(ast.Compare() | ast.BoolOp()) as test],
            ):
                node.comparators = [self.condition(test)]
            case ast.Compare():
                parts = [node.left, *node.comparators]
                # A Literal value can occur on either side of equality.
                hint = next(
                    (
                        self.slots[ast.unparse(p)]
                        for p in parts
                        if isinstance(p, (ast.Name, ast.Attribute))
                        and ast.unparse(p) in self.slots
                    ),
                    None,
                )
                left, unit = self.value(node.left, hint)
                node.left = ast.copy_location(left, node.left)
                if isinstance(unit, Tags) and any(
                    not isinstance(op, (ast.Eq, ast.NotEq)) for op in node.ops
                ):
                    reject(node, "tags only support equality")
                node.comparators = [self.expect(v, unit) for v in node.comparators]
            case _:
                reject(node, "expected projected comparison")
        return node

    def block(self, body):
        result = []
        for stmt in body:
            self.pending = []
            match stmt:
                case ast.Return(value=ast.Call(func=ast.Name(id=key)) as call) if (
                    key in self.registry.records
                ):
                    if call.args:
                        reject(stmt, "expected named fields")
                    for kw in call.keywords:
                        kw.value = self.expect(
                            kw.value, self.registry.records[key].get(kw.arg)
                        )
                case ast.Return(value=(ast.Compare() | ast.BoolOp()) as test):
                    stmt.value = self.condition(test)
                case ast.Return(value=ast.expr() as v):
                    stmt.value = self.expect(v, self.slots.get("result"))
                case ast.Assign(targets=[ast.Name(id=key)], value=v):
                    expr, unit = self.value(v)
                    if key in self.slots and not compatible(self.slots[key], unit):
                        reject(stmt, "cannot change projected units")
                    stmt.value = ast.copy_location(expr, v)
                    self.slots[key] = unit
                case ast.Assert():
                    stmt.test = self.condition(stmt.test)
                case ast.If():
                    stmt.test = self.condition(stmt.test)
                    result.extend(self.pending)
                    stmt.body = self.block(stmt.body)
                    stmt.orelse = self.block(stmt.orelse)
                case ast.Match(subject=ast.Name(id=key)):
                    domain = self.slots.get(key)
                    for case in stmt.cases:
                        for pat in ast.walk(case.pattern):
                            if isinstance(pat, ast.MatchValue):
                                pat.value = self.expect(pat.value, domain)
                        if case.guard:
                            self.pending = None
                            case.guard = self.condition(case.guard)
                        case.body = self.block(case.body)
                    enums.exhaustive(stmt.cases, domain)
                case _:
                    reject(stmt, "unsupported statement in projected function")
            result.extend(self.pending or ())
            result.append(stmt)
            self.pending = None
        return result
