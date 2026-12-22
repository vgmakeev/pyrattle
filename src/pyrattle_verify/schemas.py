"""Read frozen dataclasses and Pydantic v2 schemas and validate explicit JSON entry points.

Only syntactically recognized validators produce a record from an external
value. Never import the checked file or run its annotations or validators.
"""

import ast
from dataclasses import dataclass, field
from typing import Any, NoReturn, override

from .models import Boundary
from .optional_imports import ROLES

_ALLOWED = {
    "collections.abc": {"Callable"},
    "contextlib": {"AbstractContextManager"},
    "dataclasses": {"dataclass"},
    "typing": {"Callable", "Protocol", "Self", "Literal", "Annotated", "Optional"},
    "pydantic": {
        "BaseModel",
        "Field",
        "ConfigDict",
        "model_validator",
        "validate_call",
    },
    "pyrattle_verify": set(ROLES),
}
_BUILTINS = {
    "min",
    "max",
    "abs",
    "sum",
    "any",
    "ValueError",
    "exec",
    "eval",
    "__import__",
    "int",
    "bool",
    "bytes",
    "str",
    "dict",
    "object",
}
_BOUNDS = {"gt": ast.Gt, "ge": ast.GtE, "lt": ast.Lt, "le": ast.LtE}


def reject(node: ast.expr | ast.stmt, reason: str) -> NoReturn:
    raise ValueError(f"line {node.lineno}: {reason}")


@dataclass(frozen=True)
class Column:
    bounds: tuple[tuple[type[ast.cmpop], int], ...] = ()
    choices: tuple[str, ...] = ()
    kind: str = "int"

    def claims(self, key, line):
        from . import python_ir as ir

        ref = ir.Read(key, line)
        arg = ir.Length(ref) if self.kind == "list[int]" else ref
        return tuple(ir.Compare(arg, op, n) for op, n in self.bounds)


def _int_field(value: ast.expr, imported: set[str], *, length=False) -> Column:
    rules = {"min_length": ast.GtE, "max_length": ast.LtE} if length else _BOUNDS
    bounds = []
    match value:
        case ast.Call(func=ast.Name(id="Field"), args=[], keywords=options) if (
            "Field" in imported
        ):
            for option in options:
                if (
                    option.arg == "strict"
                    and isinstance(option.value, ast.Constant)
                    and option.value.value is True
                ):
                    continue
                if option.arg not in rules:
                    reject(value, "unsupported Field option or default")
                bound = ast.literal_eval(option.value)
                if type(bound) is not int:
                    reject(value, "Field bounds must be literal integers")
                if length and bound < 0:
                    reject(value, "negative Field length")
                bounds.append((rules[option.arg], bound))
        case _:
            reject(value, "expected Field with integer bounds")
    return Column(tuple(bounds), kind="list[int]" if length else "int")


def _annotated(ann: ast.expr, imported: set[str], *, allow_list=False) -> Column:
    match ann:
        case ast.Subscript(
            value=ast.Name(id="Annotated"),
            slice=ast.Tuple(elts=[ast.Name(id="int"), value]),
        ) if "Annotated" in imported:
            return _int_field(value, imported)
        case ast.Subscript(
            value=ast.Name(id="Annotated"),
            slice=ast.Tuple(
                elts=[
                    ast.Subscript(value=ast.Name(id="list"), slice=ast.Name(id="int")),
                    value,
                ]
            ),
        ) if allow_list and "Annotated" in imported:
            return _int_field(value, imported, length=True)
        case _:
            reject(ann, "expected an Annotated integer or list with Field bounds")


def _column(stmt: ast.AnnAssign, imported: set[str]) -> Column:
    match stmt.annotation:
        case ast.Subscript(value=ast.Name(id="list"), slice=ast.Name(id="int")) if (
            stmt.value is None
        ):
            return Column(kind="list[int]")
        case ast.BinOp(
            left=ast.Name(id="int"), op=ast.BitOr(), right=ast.Constant(value=None)
        ) if stmt.value is None:
            return Column(kind="int | None")
        case ast.Name(id="int"):
            return Column() if stmt.value is None else _int_field(stmt.value, imported)
        case ast.Subscript(value=ast.Name(id="Annotated")) if stmt.value is None:
            return _annotated(stmt.annotation, imported, allow_list=True)
        case ast.Subscript(value=ast.Name(id="Literal"), slice=values) if (
            "Literal" in imported and stmt.value is None
        ):
            nodes = values.elts if isinstance(values, ast.Tuple) else [values]
            choices = []
            for item in nodes:
                if (
                    not isinstance(item, ast.Constant)
                    or type(item.value) is not str
                    or item.value in choices
                ):
                    reject(stmt, "expected distinct Literal strings")
                choices.append(item.value)
            if not choices:
                reject(stmt, "empty Literal")
            return Column(((ast.GtE, 0), (ast.Lt, len(choices))), tuple(choices))
        case _:
            reject(stmt, "expected int, int | None, list[int] or Literal strings")


class Model(dict[str, Column]):
    def __init__(self):
        super().__init__()
        self.frozen = False
        self.guards: list[ast.Compare] = []
        self.contexts: dict[str, dict[str, str]] = {}
        self.methods: dict[str, Any] = {}


def _validator(node: ast.FunctionDef, imported: set[str], model: str, frozen: bool):
    match node.decorator_list:
        case [] if frozen and node.name == "__post_init__":
            pass
        case [
            ast.Call(
                func=ast.Name(id="model_validator"),
                args=[],
                keywords=[ast.keyword(arg="mode", value=ast.Constant(value="after"))],
            )
        ] if not frozen and "model_validator" in imported:
            pass
        case _:
            reject(node, "only after model validators are supported")
    args = node.args
    if (
        node.type_params
        or (not frozen and node.name.startswith(("_", "model_")))
        or [a.arg for a in args.args] != ["self"]
        or args.args[0].annotation
        or args.defaults
        or args.posonlyargs
        or args.kwonlyargs
        or args.vararg
        or args.kwarg
        or (
            node.returns is not None
            and not (
                frozen
                and isinstance(node.returns, ast.Constant)
                and node.returns.value is None
            )
            and not (
                isinstance(node.returns, ast.Name)
                and node.returns.id == "Self"
                and "Self" in imported
                or isinstance(node.returns, ast.Constant)
                and node.returns.value == model
            )
        )
    ):
        reject(node, "expected an after validator with a single self parameter")
    match node.body[-1]:
        case _ if frozen:
            pass
        case ast.Return(value=ast.Name(id="self")) if len(node.body) > 1:
            pass
        case _:
            reject(node, "validator must end with return self")
    inverse: dict[type[ast.cmpop], type[ast.cmpop]] = {
        ast.Gt: ast.LtE,
        ast.GtE: ast.Lt,
        ast.Lt: ast.GtE,
        ast.LtE: ast.Gt,
        ast.Eq: ast.NotEq,
        ast.NotEq: ast.Eq,
    }
    for stmt in node.body if frozen else node.body[:-1]:
        match stmt:
            case ast.If(
                test=test,
                body=[
                    ast.Raise(
                        exc=ast.Call(
                            func=ast.Name(id="ValueError"),
                            args=[] | [ast.Constant(value=str())],
                            keywords=[],
                        ),
                        cause=None,
                    )
                ],
                orelse=[],
            ):
                pass
            case _:
                reject(stmt, "expected a guard raising ValueError")
        negated = isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not)
        if negated:
            test = test.operand
        if (
            not isinstance(test, ast.Compare)
            or len(test.ops) != 1
            or type(test.ops[0]) not in inverse
        ):
            reject(test, "expected one integer comparison")
        if not negated:
            test.ops[0] = inverse[type(test.ops[0])]()
        yield test


def _model(node: ast.ClassDef, imported: set[str]) -> Model:
    fields = Model()
    if node.type_params or node.keywords:
        reject(node, "unexpected class parameters")
    match node.bases, node.decorator_list:
        case [ast.Name(id="BaseModel")], [] if "BaseModel" in imported:
            pass
        case [], [ast.Call(func=ast.Name(id="dataclass"), args=[], keywords=opts)] if (
            "dataclass" in imported
        ):
            if not any(o.arg == "frozen" for o in opts) or any(
                o.arg not in {"frozen", "slots"}
                or not isinstance(o.value, ast.Constant)
                or o.value.value is not True
                for o in opts
            ):
                reject(
                    node, "expected @dataclass(frozen=True) with optional slots=True"
                )
            fields.frozen = True
        case _:
            reject(node, "expected direct BaseModel subclass or frozen dataclass")
    methods: set[str] = set()
    configured = False
    base_model = not fields.frozen
    model_frozen = fields.frozen
    for stmt in node.body:
        match stmt:
            case ast.Assign(
                targets=[ast.Name(id="model_config")],
                value=ast.Call(func=ast.Name(id="ConfigDict"), args=[], keywords=opts),
            ) if "ConfigDict" in imported and not configured and not fields.frozen:
                for opt in opts:
                    if (
                        opt.arg == "revalidate_instances"
                        and isinstance(opt.value, ast.Constant)
                        and opt.value.value == "always"
                    ):
                        continue
                    if (
                        opt.arg not in {"frozen", "strict"}
                        or not isinstance(opt.value, ast.Constant)
                        or opt.value.value is not True
                    ):
                        reject(stmt, "unsupported model_config entry")
                    if opt.arg == "frozen":
                        model_frozen = True
                configured = True
            case ast.FunctionDef() if (
                stmt.name not in fields
                and stmt.name not in methods
                and stmt.name not in imported | _BUILTINS
            ):
                methods.add(stmt.name)
                fields.guards.extend(
                    _validator(stmt, imported, node.name, fields.frozen)
                )
            case ast.AnnAssign(target=ast.Name(id=name), simple=1) if (
                name not in methods
                and not name.startswith(("_", "model_"))
                and name not in fields
                and name not in imported | _BUILTINS
            ):
                if fields.frozen and stmt.value is not None:
                    reject(stmt, "dataclass defaults are unsupported")
                fields[name] = _column(stmt, imported)
            case _:
                reject(
                    stmt,
                    "expected required fields or guarded after validators",
                )
    if base_model and not model_frozen:
        reject(node, "expected BaseModel with model_config = ConfigDict(frozen=True)")
    if not fields:
        reject(node, "empty schema")
    for guard in fields.guards:
        for part in ast.walk(guard):
            if isinstance(part, ast.Name) and part.id not in {
                "self",
                "$strlen",
                "$prefix",
                "len",
                "min",
                "max",
                "abs",
            }:
                reject(part, "expected a self field")
            if isinstance(part, ast.Attribute) and not (
                isinstance(part.value, ast.Name)
                and part.value.id == "self"
                and part.attr in fields
                and fields[part.attr].kind in {"int", "list[int]"}
                and not fields[part.attr].choices
            ):
                reject(part, "expected integer fields in validators")
    return fields


type Models = dict[str, Model]


def declarations(tree: ast.Module, boundaries=None):
    imported: set[str] = set()
    models: Models = {}
    functions: dict[str, ast.FunctionDef] = {}
    for node in tree.body:
        match node:
            case ast.ImportFrom(module=str() as module, level=0, names=aliases) if (
                not models and not functions
            ):
                for alias in aliases:
                    if (
                        alias.asname is not None
                        or alias.name in imported
                        or alias.name not in _ALLOWED.get(module, set())
                    ):
                        reject(node, "unsupported import or alias")
                    imported.add(alias.name)
            case ast.ClassDef() if (
                not functions
                and node.name
                not in models.keys() | imported | _BUILTINS | {"len", "list"}
            ):
                if (
                    "Protocol" in imported
                    and len(node.bases) == 1
                    and isinstance(node.bases[0], ast.Name)
                    and node.bases[0].id == "Protocol"
                ):
                    from .protocols import parse

                    models[node.name] = parse(node, imported, models, boundaries or {})
                else:
                    models[node.name] = _model(node, imported)
            case ast.FunctionDef() if (
                node.name
                not in models.keys()
                | functions.keys()
                | {"len", "list"}
                | imported
                | _BUILTINS
                | _ALLOWED["pyrattle_verify"]
            ):
                functions[node.name] = node
            case _:
                reject(node, "expected named imports, schemas, then distinct functions")
    if not functions:
        raise ValueError("no functions to check")
    return imported, models, functions


@dataclass
class Layout:
    parameters: dict[str, str] = field(default_factory=dict)
    ports: dict[str, Model] = field(default_factory=dict)
    records: dict[str, str] = field(default_factory=dict)
    columns: dict[str, Column] = field(default_factory=dict)
    validations: list[dict[str, str | int]] = field(default_factory=list)
    boundary: Boundary | None = None
    model_wp: bool = False
    frozen_records: set[str] = field(default_factory=set)
    result_model: str | None = None
    result_fields: dict[str, Column] = field(default_factory=dict)
    boolean: bool = False
    output: Column = Column()
    annotated: bool = False
    refinements: dict[str, Column] = field(default_factory=dict)
    composed: bool = False
    division: bool = False
    summation: bool = False
    routed: bool = False
    union: Any = None
    shapes: dict[str, Any] = field(default_factory=dict)
    nested: set[str] = field(default_factory=set)
    rows: Any = None
    views: dict[str, str] = field(default_factory=dict)
    maps: dict[str, str] = field(default_factory=dict)
    map_literals: tuple[int, ...] = ()
    text_literals: tuple[int, ...] = ()
    refined: bool = False
    disjoint: bool = False
    sizes: dict[str, int] = field(default_factory=dict)
    validate_call: bool = False

    list_size: int | None = None
    prefix: int = 0
    suffix: int = 0
    map_keys: tuple[str, ...] = ()

    def names(self, key: str) -> list[str]:
        if key in self.records:
            return [k for k in self.columns if k.startswith(key + ".")]
        return [key]

    def record(self, key: str, model: str, models: Models):
        self.records[key] = model
        if models[model].frozen:
            self.frozen_records.add(key)
        if models[model].methods:
            self.ports[key] = models[model]
            self.model_wp = True
        if (
            models[model].frozen
            or models[model].guards
            or any(col.kind != "int" for col in models[model].values())
        ):
            self.model_wp = True
        for name, col in models[model].items():
            self.columns[f"{key}.{name}"] = col

    def witness(self, values: dict[str, int]) -> dict[str, Any]:
        result: dict[str, Any] = {}
        for key, kind in self.parameters.items():
            if kind == "int | None":
                result[key] = values[key] if values[f"{key}.present"] else None
            elif kind == "list[int]":
                size = self.sizes.get(key, self.list_size)
                if size is None:
                    size = values[f"{key}.size"]
                    if size > 4096:
                        raise ValueError("list witness too large")
                    count = self.prefix + self.suffix
                    slots = [values[f"{key}.{i}"] for i in range(count)]
                    if size < count:
                        result[key] = slots[:size]
                    else:
                        result[key] = (
                            slots[: self.prefix]
                            + [0] * (size - count)
                            + slots[self.prefix :]
                        )
                else:
                    result[key] = [values[f"{key}.{i}"] for i in range(size)]
            elif kind == "dict[str, int]":
                data = {
                    name: values[f"{key}.{i}"]
                    for i, name in enumerate(self.map_keys)
                    if values[f"{key}.has{i}"]
                }
                other = values[f"{key}.other"]
                if other > 4096:
                    raise ValueError("dictionary witness too large")
                unused = set(self.map_keys)
                for i in range(other + len(unused)):
                    if not other:
                        break
                    if str(i) not in unused:
                        data[str(i)] = 0
                        other -= 1
                result[key] = data
        for key, value in values.items():
            if (
                key.partition(".")[0] in result
                and key.partition(".")[0] not in self.records
            ):
                continue
            root, _, attr = key.partition(".")
            if attr:
                choices = self.columns[key].choices
                result.setdefault(root, {})[attr] = choices[value] if choices else value
            else:
                result[root] = value
        return result


def layout(node: ast.FunctionDef, models: Models, imported: set[str]) -> Layout:
    """A raw input must be consumed exactly once and only by a validator."""
    result = Layout()
    raw = {}
    for arg in node.args.args:
        match arg.annotation:
            case ast.Subscript(value=ast.Name(id="list"), slice=ast.Name(id="int")):
                kind = "list[int]"
            case ast.Subscript(
                value=ast.Name(id="dict"),
                slice=ast.Tuple(elts=[ast.Name(id="str"), ast.Name(id="int")]),
            ):
                kind = "dict[str, int]"
            case (
                ast.BinOp(
                    left=ast.Name(id="int"),
                    op=ast.BitOr(),
                    right=ast.Constant(value=None),
                )
                | ast.BinOp(
                    left=ast.Constant(value=None),
                    op=ast.BitOr(),
                    right=ast.Name(id="int"),
                )
            ):
                kind = "int | None"
            case ast.Subscript(
                value=ast.Name(id="Optional"), slice=ast.Name(id="int")
            ) if "Optional" in imported:
                kind = "int | None"
            case ast.Name(id="int"):
                result.columns[arg.arg] = Column()
                kind = "int"
            case ast.Subscript(value=ast.Name(id="Annotated")) as ann:
                result.annotated = True
                col = _annotated(ann, imported, allow_list=True)
                kind = col.kind
                result.refinements[arg.arg] = col
                if kind == "int":
                    result.columns[arg.arg] = col
            case ast.Name(id=kind) if kind in models:
                result.record(arg.arg, kind, models)
            case ast.Name(id="bytes" | "str" as kind):
                raw[arg.arg] = "model_validate_json"
            case ast.Subscript(
                value=ast.Name(id="dict"),
                slice=ast.Tuple(elts=[ast.Name(id="str"), ast.Name(id="object")]),
            ):
                kind = "dict"
                raw[arg.arg] = "model_validate"
            case _:
                reject(
                    node,
                    "unsupported parameter type",
                )
        if (
            kind in {"list[int]", "dict[str, int]"}
            and kind in result.parameters.values()
        ):
            if (
                not node.decorator_list
                or not isinstance(node.decorator_list[0], ast.Name)
                or node.decorator_list[0].id != "verified"
            ):
                reject(
                    node,
                    "multiple mutable inputs of the same type need @verified for disjointness",
                )
            result.disjoint = True
        if kind == "int | None":
            result.columns[f"{arg.arg}.present"] = Column(((ast.GtE, 0), (ast.LtE, 1)))
            result.columns[arg.arg] = Column()
        result.parameters[arg.arg] = kind
    match node.returns:
        case ast.Name(id=kind) if kind in models:
            if models[kind].methods:
                reject(node, "cannot construct a Protocol")
            result.result_model = kind
            if models[kind].frozen:
                result.frozen_records.add("result")
            result.result_fields = dict(models[kind])
            result.model_wp = True
        case ast.Name(id="int" | "bool" as kind):
            result.boolean = kind == "bool"
        case ast.Subscript() as ann:
            result.output = _annotated(ann, imported, allow_list=True)
            if not result.output.bounds:
                reject(node, "expected at least one return bound")
        case _:
            reject(node, "expected int or bool return type")
    if not raw:
        return result
    # A boundary has a straight-line prefix and a single checked handoff.
    # No casts, mutation, branches, aliases, handler fallback or ignored input.
    for stmt in node.body[:-1]:
        match stmt:
            case ast.Assign(
                targets=[ast.Name(id=dest)],
                value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id=model), attr=method),
                    args=[ast.Name(id=source)],
                    keywords=[],
                ),
            ) if (
                model in models
                and model not in result.parameters
                and raw.get(source) == method
                and dest
                not in result.parameters.keys() | result.records.keys() | models.keys()
                and dest != "result"
            ):
                result.record(dest, model, models)
                result.validations.append(
                    {
                        "input": source,
                        "method": method,
                        "model": model,
                        "binding": dest,
                        "line": stmt.lineno,
                    }
                )
                del raw[source]
            case _:
                reject(
                    stmt,
                    "external input requires direct Pydantic validation before handoff",
                )
    tail = node.body[-1]
    if raw or not isinstance(tail, ast.Return) or not isinstance(tail.value, ast.Call):
        reject(tail, "validate each external input and return a checked function call")
    if not isinstance(tail.value.func, ast.Name):
        reject(tail, "expected a checked function name")
    for validation in result.validations:
        validation["target"] = tail.value.func.id
    return result


def validate_options(deco: ast.expr, imported: set[str]) -> bool:
    """Recognize only decorators that preserve the domain of valid inputs."""
    if not isinstance(deco, ast.Call):
        return False
    returns = False
    for option in deco.keywords:
        match option:
            case ast.keyword(arg="validate_return", value=ast.Constant(value=True)):
                returns = True
            case ast.keyword(
                arg="config",
                value=ast.Call(
                    func=ast.Name(id="ConfigDict"),
                    args=[],
                    keywords=[
                        ast.keyword(arg="strict", value=ast.Constant(value=True))
                    ],
                ),
            ) if "ConfigDict" in imported:
                continue
            case _:
                reject(deco, "unsupported validate_call option")
    return returns


class Project(ast.NodeTransformer):
    """Flatten fields to internal names. Dots cannot occur in a Python identifier."""

    def __init__(self, info: Layout):
        self.info = info

    def _field(self, node: ast.expr) -> str | None:
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            key = f"{node.value.id}.{node.attr}"
            if node.value.id == "result" and node.attr in self.info.result_fields:
                return key
            if (
                node.value.id.startswith("old_")
                and node.value.id[4:] in self.info.ports
                and key[4:] in self.info.columns
            ):
                return key
            if key in self.info.columns:
                return key
        return None

    @override
    def visit_Compare(self, node: ast.Compare):
        if len(node.ops) == 1 and isinstance(node.ops[0], (ast.Eq, ast.NotEq)):
            for field_node, text in (
                (node.left, node.comparators[0]),
                (node.comparators[0], node.left),
            ):
                key = self._field(field_node)
                if key is not None and (
                    choices := self.info.columns.get(key, Column()).choices
                ):
                    if not isinstance(text, ast.Constant) or text.value not in choices:
                        reject(node, "compare Literal fields only to a declared string")
                    node.left = ast.copy_location(
                        ast.Name(id=key, ctx=ast.Load()), field_node
                    )
                    node.comparators = [
                        ast.copy_location(ast.Constant(choices.index(text.value)), text)
                    ]
                    return node
        return self.generic_visit(node)

    @override
    def visit_Call(self, node: ast.Call):
        if (
            isinstance(node.func, ast.Attribute)
            and isinstance(node.func.value, ast.Name)
            and node.func.value.id in self.info.ports
            and node.func.attr in self.info.ports[node.func.value.id].methods
        ):
            node.func = ast.copy_location(
                ast.Name(id=node.func.value.id + "." + node.func.attr, ctx=ast.Load()),
                node.func,
            )
            return self.generic_visit(node)
        # Only the statement lowerer may admit list.append, list.pop and dict.get. Project its
        # argument here without treating the method name as a model field.
        if (
            isinstance(node.func, ast.Attribute)
            and node.func.attr in {"append", "get", "pop"}
            and isinstance(node.func.value, ast.Name)
        ):
            node.args = [self.visit(arg) for arg in node.args]
            return node
        return self.generic_visit(node)

    @override
    def visit_Attribute(self, node: ast.Attribute):
        key = self._field(node)
        if key is None or not isinstance(node.ctx, ast.Load):
            reject(node, "unsupported field access, mutation or external call")
        if self.info.columns.get(key, Column()).choices:
            reject(node, "Literal field requires == or != with a string")
        return ast.copy_location(ast.Name(id=key, ctx=ast.Load()), node)
