"""Erase units only after checking operand compatibility on a private syntax tree."""

import ast
from copy import deepcopy

from ..schemas import reject
from . import Boundary, Model, enums, temporal
from .binary import BINARY, Binary, prefix
from .calls import Calls, Signature
from .decimal import LIMIT, Fixed, fixed
from .enums import Tags
from .temporal import DATE, DAY, DELTA, TIME, TYPES
from .text import FLAG, TEXT, Text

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
    if isinstance(a, Text) and isinstance(b, Text):
        return a.name == b.name
    return a == b


class Registry:
    def __init__(self):
        self.imports: set[str] = set()
        self.frozen: set[str] = set()
        self.fields: dict[str, list[str]] = {}
        self.record_helpers: set[str] = set()
        self.helpers: dict[str, Signature] = {}
        self.methods: dict[tuple[str, str], Signature] = {}
        self.enums: dict[str, Tags] = {}
        self.records: dict[str, dict[str, Model]] = {}

    def annotation(self, ann, value=None):
        key = name(ann)
        if (
            isinstance(ann, ast.Subscript)
            and name(ann.value) == "Annotated"
            and isinstance(ann.slice, ast.Tuple)
            and len(ann.slice.elts) == 2
            and name(ann.slice.elts[0]) in {"str", "bytes"}
            and "Annotated" in self.imports
        ):
            if value is not None:
                reject(ann, "unexpected string default")
            value = ann.slice.elts[1]
            key = name(ann.slice.elts[0])
        if key in {"str", "bytes"}:
            model = TEXT if key == "str" else BINARY
            if value is None:
                return model
            from ..schemas import _int_field

            low, high = TEXT.low, TEXT.high
            for op, n in _int_field(value, self.imports, length=True).bounds:
                if op is ast.GtE:
                    low = max(low, n)
                else:
                    high = min(high, n)
            if low > high:
                reject(ann, "empty string domain")
            return type(model)(key, low, high)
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
                if (
                    isinstance(value, ast.Constant)
                    and type(value.value) is int
                    and "Decimal" in self.imports
                ):
                    if not 0 <= value.value <= 18:
                        reject(value, "expected Decimal scale between 0 and 18")
                    return Fixed("Decimal", -LIMIT, LIMIT, value.value)
            elif key != "Decimal":
                return None
            if value is None or not {"Field", "Decimal"} <= self.imports:
                reject(ann, "expected Decimal with explicit Field scale")
            return fixed(value)
        if value is not None:
            reject(value, "projected fields cannot have defaults")
        return model

    def record(self, node, protocol):
        if not node.bases and node.decorator_list:
            self.frozen.add(node.name)
        self.fields[node.name] = [
            s.target.id
            for s in node.body
            if isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name)
        ]
        fields = self.records[node.name] = {}
        for stmt in node.body:
            if (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and (
                    model := FLAG
                    if name(stmt.annotation) == "bool" and stmt.value is None
                    else self.annotation(stmt.annotation, stmt.value)
                )
            ):
                fields[stmt.target.id] = model
                stmt.annotation = ast.copy_location(
                    ast.Name("int", ast.Load()), stmt.annotation
                )
                stmt.value = None
        if fields and not protocol:
            expr = Lower(self, {"self." + k: v for k, v in fields.items()})
            for method in node.body:
                if isinstance(method, ast.FunctionDef):
                    for guard in method.body:
                        if isinstance(guard, ast.If):
                            guard.test = temporal.utc_guard(
                                guard.test, fields, self.imports
                            ) or expr.condition(guard.test)

    def function(self, fn, owner=None, *, collect=False) -> Boundary | None:
        slots = {}
        bindings = {}
        if owner:
            bindings["self"] = owner
            slots.update({"self." + k: v for k, v in self.records[owner].items()})

        def erase(key, ann):
            if name(ann) == "bool" and key != "result":
                slots[key] = FLAG
                return ast.copy_location(ast.Name("int", ast.Load()), ann)
            if model := self.annotation(ann):
                slots[key] = model
                return ast.copy_location(ast.Name("int", ast.Load()), ann)
            if name(ann) in self.records:
                bindings[key] = name(ann)
            for field, col in self.records.get(name(ann), {}).items():
                slots[f"{key}.{field}"] = col
            return ann

        for arg in fn.args.args:
            arg.annotation = erase(arg.arg, arg.annotation)
        fn.returns = erase("result", fn.returns)
        if collect:
            self.helpers[fn.name] = Signature(
                [a.arg for a in fn.args.args],
                bindings,
                Boundary(slots),
                name(fn.returns) == "bool",
            )
            return None
        ports = {port for port, _ in self.methods}
        signatures = [
            sig
            for call in ast.walk(fn)
            if isinstance(call, ast.Call)
            and isinstance(call.func, ast.Attribute)
            and (
                sig := self.methods.get(
                    (bindings.get(name(call.func.value)), call.func.attr)
                )
            )
        ]
        helpers = [
            self.helpers[n.func.id]
            for n in ast.walk(fn)
            if isinstance(n, ast.Call)
            and isinstance(n.func, ast.Name)
            and n.func.id in self.helpers
        ]
        signatures.extend(helpers)
        if (
            not owner
            and fn.name not in self.record_helpers
            and not any(h.boundary.slots or h.records for h in helpers)
            and not slots
            and ports.isdisjoint(bindings.values())
            and self.frozen.isdisjoint(bindings.values())
        ):
            return None
        if owner:
            self.methods[owner, fn.name] = Signature(
                [a.arg for a in fn.args.args[1:]], bindings, Boundary(slots)
            )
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
        scope = slots.copy()
        for key, kind in bindings.items():
            if owner and key == "self" or kind in ports:
                scope.update(
                    {
                        "old_" + key + "." + field: v
                        for field, v in self.records[kind].items()
                    }
                )
        expr = Lower(self, scope, bindings, signatures)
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
        if not owner:
            fn.body = expr.block(fn.body)
        return Boundary(slots, expr.product, decimal_context=expr.money is not None)

    def project(self, tree, *, skip=(), external=None) -> dict[str, Boundary]:
        imports = [node for node in tree.body if isinstance(node, ast.ImportFrom)]
        # The original JSON handoff also models Literal fields. It owns
        # validation of raw bytes, which has a separate IR and proof rule.
        uses_text_or_literal = any(
            (isinstance(n, ast.Subscript) and name(n.value) == "Literal")
            or name(n) in {"str", "bytes"}
            for n in ast.walk(tree)
        )
        for key, fn in (external or {}).items():
            info = fn.info
            records = dict(info.records)
            if info.result_model:
                records["result"] = info.result_model
            self.helpers[key] = Signature(
                list(info.parameters),
                records,
                info.boundary or Boundary({}),
                info.boolean,
            )
        record_types = {n.name for n in tree.body if isinstance(n, ast.ClassDef)}
        called = {name(x.func) for x in ast.walk(tree) if isinstance(x, ast.Call)}
        if not any(
            isinstance(n, ast.Attribute)
            and n.attr in {"model_validate_json", "model_validate"}
            for n in ast.walk(tree)
        ):
            self.record_helpers = {
                n.name
                for n in tree.body
                if isinstance(n, ast.FunctionDef)
                and n.name in called
                and (
                    name(n.returns) in record_types
                    or any(name(a.annotation) in record_types for a in n.args.args)
                )
            }
        needs_records = bool(self.record_helpers)
        if (
            not needs_records
            and not any(h.boundary.slots or h.records for h in self.helpers.values())
            and not any(
                n.module in {*IMPORTS, "dataclasses"}
                or any(a.name == "Protocol" for a in n.names)
                for n in imports
            )
            and (
                not uses_text_or_literal
                or any(
                    isinstance(n, ast.Attribute)
                    and n.attr in {"model_validate_json", "model_validate"}
                    for n in ast.walk(tree)
                )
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
                self.record(node, base == "Protocol")
                if base == "Protocol":
                    for method in node.body:
                        if isinstance(method, ast.FunctionDef):
                            signature = self.function(method, node.name)
                            if signature:
                                boundaries[f"{node.name}.{method.name}"] = signature
            if isinstance(node, ast.FunctionDef):
                if phase != 2:
                    # Project every signature before lowering any body, including forward calls.
                    for helper in tree.body:
                        if (
                            isinstance(helper, ast.FunctionDef)
                            and helper.name not in skip
                        ):
                            self.function(deepcopy(helper), collect=True)
                phase = 2
                if node.name not in skip and (boundary := self.function(node)):
                    boundaries[node.name] = boundary
            output.append(node)
        tree.body = output
        ast.fix_missing_locations(tree)
        return boundaries


class Lower:
    def __init__(self, registry: Registry, slots, bindings=None, signatures=()):
        self.calls = Calls(registry, bindings or {})
        self.registry = registry
        self.slots = slots
        self.pending: list[ast.Assert] | None = None
        self.product = False
        scales = {m.scale for m in slots.values() if isinstance(m, Fixed)}
        scales.update(
            m.scale
            for sig in signatures
            for m in sig.boundary.slots.values()
            if isinstance(m, Fixed)
        )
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
            case ast.Constant(value=bytes() as b):
                return ast.Constant(BINARY.encode(b, {})), BINARY
            case ast.Constant(value=str() as s):
                return ast.Constant(TEXT.encode(s, {})), TEXT
            case ast.Constant(value=v) if type(v) is bool:
                return ast.Constant(int(v)), FLAG
            case ast.Constant(value=None) | ast.Subscript():
                return node, None
            case ast.Call(func=ast.Name(id="len"), args=[arg], keywords=[]):
                v, unit = self.value(arg)
                if isinstance(unit, Text):
                    return ast.Call(ast.Name("$strlen", ast.Load()), [v], []), None
                if unit is None:
                    return node, None
                reject(node, "expected a sequence")
            case ast.Call(func=ast.Name(id="min" | "max"), args=[a, b], keywords=[]):
                x, unit = self.value(a)
                if isinstance(unit, (Tags, Text)) or unit == FLAG:
                    reject(node, "expected ordered numeric or temporal values")
                node.args = [x, self.expect(b, unit)]
                return node, unit
            case ast.Call(func=ast.Name(id="abs"), args=[a], keywords=[]):
                x, unit = self.value(a)
                if unit not in (None, DELTA) and not isinstance(unit, Fixed):
                    reject(node, "abs requires numbers or durations")
                node.args = [x]
                return node, unit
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
                return self.calls.field(owner, key), self.slots[f"{owner}.{key}"]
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
        from ..expressions import membership

        node = membership(node)
        match node:
            case ast.Call(
                func=ast.Attribute(value=x, attr="startswith"),
                args=[ast.Constant(value=bytes() as b)],
                keywords=[],
            ):
                value, unit = self.value(x)
                if not isinstance(unit, Binary):
                    reject(node, "expected bytes for startswith")
                return ast.copy_location(prefix(value, b), node)
            case ast.Call(func=ast.Name(id="all" | "any")):
                return node
            case ast.Constant(value=bool()):
                return node
            case ast.Call(func=ast.Name(id="$route")):
                return node
            case ast.Compare(
                left=ast.Name() | ast.Attribute(),
                ops=[ast.Is() | ast.IsNot()],
                comparators=[ast.Constant(value=None)],
            ):
                return node
            case ast.BoolOp(values=parts):
                node.values = [self.condition(x) for x in parts]
            case ast.UnaryOp(op=ast.Not()):
                node.operand = self.condition(node.operand)
            case ast.Compare(
                left=ast.Name(id="result"),
                ops=[ast.Eq()],
                comparators=[ast.Attribute() as field],
            ) if self.slots.get(ast.unparse(field)) == FLAG:
                node.comparators = [self.condition(field)]
            case ast.Compare(
                left=ast.Name(id="result"),
                ops=[ast.Eq()],
                comparators=[
                    (
                        ast.Compare()
                        | ast.BoolOp()
                        | ast.Call(func=ast.Attribute(attr="startswith"))
                    ) as test
                ],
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
                if isinstance(unit, (Tags, Text)) and any(
                    not isinstance(op, (ast.Eq, ast.NotEq)) for op in node.ops
                ):
                    reject(node, "tags only support equality")
                node.comparators = [self.expect(v, unit) for v in node.comparators]
            case ast.Name() | ast.Attribute() if (
                self.slots.get(ast.unparse(node)) == FLAG
            ):
                return ast.Compare(node, [ast.Eq()], [ast.Constant(1)])
            case _:
                reject(node, "expected projected comparison")
        return node

    def block(self, body):
        result = []
        for stmt in body:
            self.pending = []
            if expanded := self.calls.expand(stmt, self):
                call, tail = expanded
                result.extend([*self.pending, call])
                self.pending = None
                if tail:
                    result.extend(self.block(tail))
                continue
            match stmt:
                case ast.Assign(
                    targets=[ast.Name(id=key)],
                    value=ast.Call(func=ast.Name(id=helper)) as call,
                ) if (
                    helper not in self.registry.imports
                    and helper not in self.registry.records
                    and helper not in {"int", "min", "max", "abs", "len"}
                ):
                    for arg in call.args:
                        self.expect(arg, None)
                    if key in self.slots:
                        reject(
                            stmt, "cannot replace projected values with a helper result"
                        )
                case ast.Return(value=ast.Call(func=ast.Name(id=key)) as call) if (
                    key in self.registry.records
                ):
                    if call.args:
                        fields = self.registry.fields[key]
                        if key not in self.registry.frozen or len(call.args) > len(
                            fields
                        ):
                            reject(stmt, "expected named fields")
                        call.keywords[:0] = [
                            ast.keyword(k, v)
                            for k, v in zip(fields, call.args, strict=False)
                        ]
                        call.args = []
                    for kw in call.keywords:
                        kw.value = self.expect(
                            kw.value, self.registry.records[key].get(kw.arg)
                        )
                case ast.Return(value=ast.Attribute() as field) if (
                    self.slots.get(ast.unparse(field)) == FLAG
                ):
                    stmt.value = self.condition(field)
                case ast.Return(
                    value=(
                        ast.Compare()
                        | ast.BoolOp()
                        | ast.Constant(value=bool())
                        | ast.Call(func=ast.Attribute(attr="startswith"))
                    ) as test
                ):
                    stmt.value = self.condition(test)
                case ast.Return(
                    value=ast.Call(func=ast.Name(id="$abort"), args=[], keywords=[])
                ):
                    pass
                case ast.Return(value=ast.expr() as v):
                    stmt.value = self.expect(v, self.slots.get("result"))
                case ast.Assign(targets=[ast.Name(id=key)], value=v):
                    expr, unit = self.value(v)
                    if key in self.slots and not compatible(self.slots[key], unit):
                        reject(stmt, "cannot change projected units")
                    stmt.value = ast.copy_location(expr, v)
                    self.slots[key] = unit
                case ast.While(orelse=[]):
                    stmt.test = self.condition(stmt.test)
                    if self.pending:
                        reject(stmt, "loop tests must be total")
                    stmt.body = self.block(stmt.body)
                case ast.Expr(
                    value=ast.Call(
                        func=ast.Name(id="invariant" | "decreases" as marker), args=[x]
                    ) as call
                ):
                    call.args = [
                        self.condition(x)
                        if marker == "invariant"
                        else self.expect(x, None)
                    ]
                    if self.pending:
                        reject(stmt, "loop contracts must be total")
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
