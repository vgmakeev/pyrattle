"""Conservative carrier information for source-only mutation generation."""

import ast

from .models.decimal import Fixed
from .models.enums import Tags


def carrier(annotation):
    if (
        isinstance(annotation, ast.Subscript)
        and isinstance(annotation.value, ast.Name)
        and annotation.value.id == "Annotated"
        and isinstance(annotation.slice, ast.Tuple)
    ):
        annotation = annotation.slice.elts[0]
    return ast.unparse(annotation) if annotation is not None else None


class Carriers:
    def __init__(self, fn, module, boolean, domain):
        self.domain = domain
        self.result = "bool" if boolean else carrier(fn.returns)
        self.names = {a.arg: carrier(a.annotation) for a in fn.args.args}
        self.names_at_entry = set(self.names)
        self.classes = {}
        self.functions = {}
        self.fields = {}
        self.signatures = {}
        self.literal_sites = set()
        self.variants = {}
        for node in module.body if module else ():
            if isinstance(node, ast.FunctionDef):
                self.functions[node.name] = node
                self.signatures[node.name] = {
                    a.arg: carrier(a.annotation) for a in node.args.args
                }
            if isinstance(node, ast.ClassDef):
                self.classes[node.name] = node
                self.signatures[node.name] = {}
                if any(
                    ast.unparse(b) in {"Enum", "StrEnum", "IntEnum"} for b in node.bases
                ):
                    self.variants[node.name] = [
                        ast.Attribute(
                            ast.Name(node.name, ast.Load()), v.targets[0].id, ast.Load()
                        )
                        for v in node.body
                        if isinstance(v, ast.Assign)
                        and isinstance(v.targets[0], ast.Name)
                    ]
                for field in node.body:
                    if isinstance(field, ast.FunctionDef):
                        self.signatures[node.name, field.name] = {
                            a.arg: carrier(a.annotation) for a in field.args.args[1:]
                        }
                    if isinstance(field, ast.AnnAssign) and isinstance(
                        field.target, ast.Name
                    ):
                        kind = carrier(field.annotation)
                        self.fields[node.name, field.target.id] = kind
                        self.signatures[node.name][field.target.id] = kind
        for stmt in ast.walk(fn):
            if isinstance(stmt, ast.Assign) and isinstance(stmt.targets[0], ast.Name):
                self.names.setdefault(stmt.targets[0].id, self.kind(stmt.value))
            if isinstance(stmt, ast.comprehension) and isinstance(
                stmt.target, ast.Name
            ):
                self.names[stmt.target.id] = self.element(stmt.iter)

        # Boundary edits on a literal would leave its declared finite set.
        for stmt in ast.walk(fn):
            if isinstance(stmt, ast.Return):
                self._literal(stmt.value, self.result)
            if isinstance(stmt, ast.Call):
                signature = self.signature(stmt.func)
                for arg, kind in zip(stmt.args, signature.values(), strict=False):
                    self._literal(arg, kind)
                for kw in stmt.keywords:
                    self._literal(kw.value, signature.get(kw.arg))

    def _literal(self, node, kind):
        if (
            kind
            and kind.startswith("Literal[")
            and isinstance(node, (ast.Constant, ast.UnaryOp))
        ):
            self.literal_sites.add(node)

    def signature(self, func):
        if isinstance(func, ast.Name):
            return self.signatures.get(func.id, {})
        if isinstance(func, ast.Attribute):
            return self.signatures.get((self.kind(func.value), func.attr), {})
        return {}

    def element(self, node):
        seq = self.kind(node) or ""
        if seq.startswith("list["):
            return seq[5:-1]
        if seq.startswith("dict["):
            return seq.split(", ")[-1][:-1]
        return None

    def kind(self, node):
        match node:
            case ast.Name(id=k):
                return self.names.get(k)
            case ast.Attribute(value=x, attr=k):
                if isinstance(x, ast.Name) and x.id in self.variants:
                    return x.id
                return self.fields.get((self.kind(x), k))
            case ast.Constant(value=value):
                return type(value).__name__
            case ast.Subscript(value=x):
                return self.element(x)
            case ast.Call(func=ast.Name(id=k), args=args):
                if k in self.classes or k in {
                    "Decimal",
                    "date",
                    "datetime",
                    "timedelta",
                }:
                    return k
                if k in self.functions:
                    return carrier(self.functions[k].returns)
                if k in {"min", "max", "abs"} and args:
                    return self.kind(args[0])
                if k in {"len", "sum"}:
                    return "int"
            case ast.UnaryOp(operand=x):
                return self.kind(x)
            case ast.BinOp(left=a, right=b):
                left, right = self.kind(a), self.kind(b)
                if left == right and left in {"int", "Decimal", "timedelta"}:
                    return left
            case _:
                pass
        return None

    def arithmetic(self, node):
        a, b = (
            (node.left, node.right)
            if isinstance(node, ast.BinOp)
            else (node.target, node.value)
        )
        x, y = self.kind(a), self.kind(b)
        if isinstance(node.op, ast.Mult):
            return x == y == "int"
        return (x == y and x in {"int", "Decimal", "timedelta"}) or (
            x in {"date", "datetime"} and y == "timedelta"
        )

    def constants(self, kind, *, result=False):
        if result and isinstance(self.domain, Tags):
            for v in self.domain.members:
                if self.domain.name == "Literal":
                    yield ast.Constant(v)
                else:
                    yield ast.Attribute(
                        ast.Name(self.domain.name, ast.Load()), str(v), ast.Load()
                    )
        elif kind in self.variants:
            yield from self.variants[kind]
        elif kind == "Decimal" or result and isinstance(self.domain, Fixed):
            for value in ("0", "1"):
                yield ast.Call(
                    ast.Name("Decimal", ast.Load()), [ast.Constant(value)], []
                )
        else:
            for literal in {
                "int": (0, 1),
                "bool": (False, True),
                "str": ("", "x"),
                "bytes": (b"", b"x"),
            }.get(kind, ()):
                yield ast.Constant(literal)

    def swappable(self, call, a, b):
        if isinstance(call.func, ast.Name) and call.func.id in {
            "isinstance",
            "min",
            "max",
            "range",
            "timedelta",
        }:
            return False
        params = list(self.signature(call.func).values())
        if len(params) >= 2 and params[0] != params[1]:
            return False
        kind = self.kind(a)
        return kind is not None and kind == self.kind(b) and ast.dump(a) != ast.dump(b)

    def arguments(self, call):
        if isinstance(call.func, ast.Name):
            if call.func.id not in self.classes:
                return
        elif (
            not isinstance(call.func, ast.Attribute)
            or self.kind(call.func.value) not in self.classes
        ):
            return
        for arg in [*call.args, *(kw.value for kw in call.keywords)]:
            if isinstance(arg, (ast.Name, ast.Attribute)):
                for alt in self.constants(self.kind(arg)):
                    yield arg, alt
