"""Closed Protocol signatures and runtime checks on observable state."""

import ast
from dataclasses import dataclass
from types import SimpleNamespace

from . import python_ir as ir
from .expressions import predicate
from .models import Boundary
from .primitives import SCALARS
from .schemas import Column, Layout, Model, Project, _annotated, reject


@dataclass(frozen=True)
class Method:
    args: tuple[str, ...]
    result: str
    pre: tuple[ir.Predicate, ...]
    post: tuple[ir.Predicate, ...]
    boundary: Boundary
    records: dict[str, str]
    columns: dict[str, Column]

    def keys(self, owner):
        if owner in self.records:
            return [k for k in self.columns if k.startswith(owner + ".")]
        return [owner]

    @property
    def inputs(self):
        return [key for arg in self.args for key in self.keys(arg)]

    @property
    def outputs(self):
        return [] if self.result == "None" else self.keys("result")


def _method(item, model, imported, models, boundary):
    from .frontend import model_guards, parameters

    if (
        item.type_params
        or len(item.body) != 1
        or not isinstance(item.body[0], ast.Expr)
        or not isinstance(item.body[0].value, ast.Constant)
        or item.body[0].value.value is not Ellipsis
    ):
        reject(item, "Protocol methods must have an ellipsis body")
    args = parameters(item.args, item)
    if not args or args[0] != "self" or {"old_self", "result"}.intersection(args):
        reject(item, "expected self followed by typed arguments")
    layout = Layout(
        columns={
            f"{n}.{k}": col for n in ("self", "old_self") for k, col in model.items()
        }
    )

    def bind(key, ann):
        if isinstance(ann, ast.Name) and ann.id in models:
            record = models[ann.id]
            if record.methods or any(
                col.kind != "int" or col.choices for col in record.values()
            ):
                reject(item, "expected a record with projected scalar fields")
            layout.record(key, ann.id, models)
            return ann.id
        if isinstance(ann, ast.Subscript):
            layout.columns[key] = _annotated(ann, imported)
            return "int"
        kind = ast.unparse(ann) if ann else ""
        if kind == "int":
            layout.columns[key] = Column()
        elif key != "result" or kind not in {"None", "int | None"}:
            reject(item, "unsupported Protocol argument or result")
        return kind

    for arg in item.args.args[1:]:
        bind(arg.arg, arg.annotation)
    result = bind("result", item.returns)
    for slot, projection in boundary.slots.items():
        layout.columns[slot] = Column(projection.bounds())
    project = Project(layout)
    pre, post = [], []
    for d in item.decorator_list:
        match d:
            case ast.Call(
                func=ast.Name(id=kind),
                args=[ast.Lambda() as pred],
                keywords=[],
            ) if kind in {"requires", "ensures"} and kind in imported:
                allowed = set(args)
                if kind == "ensures":
                    allowed.add("old_self")
                    if result != "None":
                        allowed.add("result")
                names = set(parameters(pred.args, pred))
                if not names <= allowed or any(
                    isinstance(n, ast.Name) and n.id not in names | SCALARS.keys()
                    for n in ast.walk(pred.body)
                ):
                    reject(pred, "unknown protocol predicate argument")
                project.visit(pred)
                spec = predicate(pred)
                if (
                    spec.guarded
                    or spec.when
                    or (
                        spec.skip_if
                        and (
                            result != "int | None"
                            or not isinstance(spec.skip_if.left, ir.Presence)
                            or spec.skip_if.left.owner.name != "result"
                            or spec.skip_if.right != 0
                        )
                    )
                ):
                    reject(pred, "unsupported protocol guard")
                if result == "int | None" and "result" in names and not spec.skip_if:
                    reject(pred, "guard nullable method results with is None")
                (pre if kind == "requires" else post).append(spec)
            case _:
                reject(d, "expected protocol contract")
    if not post:
        reject(item, "missing protocol ensures")

    # State must be in-domain both on entry and on return. Record arguments
    # carry the same constraints as ordinary verified function parameters.
    for key, col in layout.columns.items():
        if key.startswith("old_self."):
            continue
        root = key.partition(".")[0]
        claims = tuple(
            ir.Compare(ir.Read(key, item.lineno), op, n) for op, n in col.bounds
        )
        from .models.text import Text

        projection = boundary.slots.get(key)
        if isinstance(projection, Text):
            claims += projection.lengths(key, item.lineno)
        if claims:
            bound = ir.Predicate(frozenset([root]), claims, False, item.lineno)
            if root != "result":
                pre.append(bound)
            if root in {"result", "self"}:
                post.append(bound)
    for key, kind in layout.records.items():
        guards = tuple(model_guards(models[kind], key, project))
        if guards:
            (post if key == "result" else pre).append(
                ir.Predicate(frozenset([key]), guards, False, item.lineno)
            )
    return Method(
        tuple(args[1:]),
        result,
        tuple(pre),
        tuple(post),
        boundary,
        layout.records,
        layout.columns,
    )


def parse(node: ast.ClassDef, imported: set[str], models, boundaries) -> Model:
    if node.decorator_list or node.keywords or node.type_params:
        reject(node, "expected a plain Protocol")
    model = Model()
    for item in node.body:
        match item:
            case ast.AnnAssign(target=ast.Name(id=key), annotation=ann, value=None) if (
                not model.methods and key not in model and not key.startswith("_")
            ):
                model[key] = (
                    Column()
                    if isinstance(ann, ast.Name) and ann.id == "int"
                    else _annotated(ann, imported)
                )
            case ast.FunctionDef() if (
                model
                and item.name not in model
                and item.name not in model.methods
                and not item.name.startswith("_")
            ):
                boundary = boundaries.get(f"{node.name}.{item.name}", Boundary({}))
                model.methods[item.name] = _method(
                    item, model, imported, models, boundary
                )
            case _:
                reject(item, "expected state fields followed by Protocol methods")
    if not model.methods:
        reject(node, "empty Protocol")
    return model


class Adapter:
    """Keep concrete objects for Python and project only for contract evaluation."""

    def __init__(self, target, model: Model, namespace, *, watched=()):
        self._target = target
        self._model = model
        self._namespace = namespace
        self._watched = watched
        self._snapshot()
        if any(
            not callable(getattr(target, key, None))
            for key in model.methods.keys() | model.contexts.keys()
        ):
            raise TypeError("missing Protocol method")

    def _snapshot(self):
        from . import _check_field

        values = {key: getattr(self._target, key, None) for key in self._model}
        method = next(iter(self._model.methods.values()))
        for key, value in values.items():
            tag = method.boundary.encode("self." + key, value, self._namespace)
            _check_field(key, tag, self._model[key])
        return SimpleNamespace(**values)

    def __getattr__(self, name):
        if name in self._model:
            return getattr(self._snapshot(), name)
        if name in self._model.contexts:

            def create():
                from . import ContractError

                before = self._snapshot()
                manager = getattr(self._target, name)()
                if self._snapshot() != before:
                    raise ContractError(
                        "context factory changed protocol state before enter"
                    )
                return Managed(self, manager, self._model.contexts[name])

            return create
        return self._method(name, getattr(self._target, name))

    def _method(self, name, action):
        if name not in self._model.methods:
            raise AttributeError(name)
        method = self._model.methods[name]

        def project(owner, value):
            from . import _check_field

            kind = method.records.get(owner)
            if kind and type(value) is not self._namespace[kind]:
                raise TypeError(f"expected an exact {kind}")
            tags = {}
            fields = {}
            for key in method.keys(owner):
                field = key.partition(".")[2]
                raw = getattr(value, field, None) if field else value
                tag = method.boundary.encode(key, raw, self._namespace)
                _check_field(key, tag, method.columns[key])
                tags[key] = tag
                fields[field] = raw
            if kind:
                from . import _validate_record

                _validate_record(self._namespace[kind], fields)
            return tags

        def state():
            return {
                "self." + k: method.boundary.encode("self." + k, v, self._namespace)
                for k, v in vars(self._snapshot()).items()
            }

        def invoke(*args):
            from . import ContractError
            from .symbolic import conditions
            from .values import Env, constant

            def check(predicates, values):
                env: Env = {key: constant(v) for key, v in values.items()}
                for spec in predicates:
                    if spec.skip_if and "result" not in values:
                        continue
                    if not all(c.evaluate({}) for c in conditions(spec.claims, env)):
                        raise ContractError(f"Protocol contract failed for {name}")

            with method.boundary.context():
                args_env = {}
                for key, value in zip(method.args, args, strict=True):
                    args_env.update(project(key, value))
                before = state()
                check(method.pre, args_env | before)
            watched_before = [
                (arg_name, obj, obj.copy()) for arg_name, obj in self._watched
            ]
            value = action(*args)
            for arg_name, obj, snap in watched_before:
                if obj != snap:
                    raise ContractError(
                        f"Protocol method {name} mutated caller argument {arg_name}"
                    )
            with method.boundary.context():
                if method.result == "None" or (
                    method.result == "int | None" and value is None
                ):
                    if value is not None:
                        raise TypeError(f"unexpected result for {name}")
                elif method.result == "int | None":
                    if type(value) is not int:
                        raise TypeError(f"unexpected result for {name}")
                    args_env["result"] = value
                else:
                    args_env.update(project("result", value))
                check(
                    method.post,
                    args_env | {"old_" + k: v for k, v in before.items()} | state(),
                )
            return value

        return invoke


class Managed:
    """Check the actual context manager without calling the modeled hooks twice."""

    def __init__(self, adapter, manager, actions):
        self.adapter, self.manager, self.actions = adapter, manager, actions

    def __enter__(self):
        return self.adapter._method(self.actions["enter"], self.manager.__enter__)()

    def __exit__(self, typ, value, tb):
        from . import ContractError

        def exit_manager():
            if self.manager.__exit__(typ, value, tb):
                raise ContractError("a checked context cannot suppress exceptions")

        hook = self.actions["commit" if typ is None else "rollback"]
        self.adapter._method(hook, exit_manager)()
        return False
