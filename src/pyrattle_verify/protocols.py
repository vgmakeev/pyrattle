"""Closed Protocol signatures and runtime checks on the observable ghost state."""

import ast
from dataclasses import dataclass
from types import SimpleNamespace

from . import python_ir as ir
from .expressions import predicate
from .schemas import Column, Layout, Model, Project, reject


@dataclass(frozen=True)
class Method:
    args: tuple[str, ...]
    result: str
    pre: tuple[ir.Predicate, ...]
    post: tuple[ir.Predicate, ...]


def parse(node: ast.ClassDef, imported: set[str]) -> Model:
    from .frontend import parameters

    if node.decorator_list or node.keywords or node.type_params:
        reject(node, "expected a plain Protocol")
    model = Model()
    for item in node.body:
        match item:
            case ast.AnnAssign(
                target=ast.Name(id=key), annotation=ast.Name(id="int"), value=None
            ) if not model.methods and key not in model and not key.startswith("_"):
                model[key] = Column()
            case ast.FunctionDef() if (
                model
                and item.name not in model
                and item.name not in model.methods
                and not item.name.startswith("_")
            ):
                if (
                    item.type_params
                    or len(item.body) != 1
                    or not isinstance(item.body[0], ast.Expr)
                    or not isinstance(item.body[0].value, ast.Constant)
                    or item.body[0].value.value is not Ellipsis
                ):
                    reject(item, "Protocol methods must have an ellipsis body")
                args = parameters(item.args, item)
                if (
                    not args
                    or args[0] != "self"
                    or {"old_self", "result"}.intersection(args)
                    or any(
                        not isinstance(a.annotation, ast.Name)
                        or a.annotation.id != "int"
                        for a in item.args.args[1:]
                    )
                ):
                    reject(item, "expected self followed by integer arguments")
                result = ast.unparse(item.returns) if item.returns else ""
                if result not in {"None", "int", "int | None"}:
                    reject(item, "unsupported Protocol result")
                layout = Layout(
                    columns={
                        f"{n}.{k}": Column()
                        for n in ("self", "old_self")
                        for k in model
                    }
                )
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
                                isinstance(n, ast.Name) and n.id not in names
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
                                        or not isinstance(
                                            spec.skip_if.left, ir.Presence
                                        )
                                        or spec.skip_if.left.owner.name != "result"
                                        or spec.skip_if.right != 0
                                    )
                                )
                            ):
                                reject(pred, "unsupported protocol guard")
                            if (
                                result == "int | None"
                                and "result" in names
                                and not spec.skip_if
                            ):
                                reject(
                                    pred, "guard nullable method results with is None"
                                )
                            (pre if kind == "requires" else post).append(spec)
                        case _:
                            reject(d, "expected protocol contract")
                if not post:
                    reject(item, "missing protocol ensures")
                model.methods[item.name] = Method(
                    tuple(args[1:]), result, tuple(pre), tuple(post)
                )
            case _:
                reject(
                    item, "expected integer state fields followed by Protocol methods"
                )
    if not model.methods:
        reject(node, "empty Protocol")
    return model


class Adapter:
    """Call the supplied object directly and validate only its declared projection."""

    def __init__(self, target, model: Model):
        self._target = target
        self._model = model
        self._snapshot()
        if any(not callable(getattr(target, key, None)) for key in model.methods):
            raise TypeError("missing Protocol method")

    def _snapshot(self):
        values = {key: getattr(self._target, key, None) for key in self._model}
        if any(type(v) is not int for v in values.values()):
            raise TypeError("Protocol ghost fields must be exact integers")
        return SimpleNamespace(**values)

    def __getattr__(self, name):
        if name in self._model:
            return getattr(self._snapshot(), name)
        if name not in self._model.methods:
            raise AttributeError(name)
        method = self._model.methods[name]

        def invoke(*args):
            from . import ContractError
            from .symbolic import conditions
            from .values import Env, constant

            if any(type(v) is not int for v in args):
                raise TypeError("Protocol methods require integer arguments")
            values = dict(zip(method.args, args, strict=True))

            def check(predicates, result=None):
                env: Env = {k: constant(v) for k, v in values.items()}
                env.update(
                    {
                        "self." + k: constant(v)
                        for k, v in vars(self._snapshot()).items()
                    }
                )
                if result is not None:
                    env["result"] = constant(result)
                for spec in predicates:
                    if spec.skip_if and result is None:
                        continue
                    if not all(c.evaluate({}) for c in conditions(spec.claims, env)):
                        raise ContractError(f"Protocol contract failed for {name}")

            check(method.pre)
            values.update(
                {"old_self." + k: v for k, v in vars(self._snapshot()).items()}
            )
            value = getattr(self._target, name)(*args)
            if (value is None and method.result == "int") or (
                value is not None
                and (method.result == "None" or type(value) is not int)
            ):
                raise TypeError(f"unexpected result for {name}")
            check(method.post, value)
            return value

        return invoke
