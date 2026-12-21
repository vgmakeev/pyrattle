"""Flatten paths and identify lists of records before projection."""

import ast
from copy import deepcopy
from dataclasses import dataclass
from typing import override

from .models import Boundary
from .schemas import reject


@dataclass
class Shape:
    name: str
    children: dict[str, str]
    leaves: list[ast.AnnAssign]


def key(node):
    return node.id if isinstance(node, ast.Name) else ""


def unpack(call, shape):
    names = list(shape.children)
    if len(call.args) > len(names):
        reject(call, "too many record arguments")
    args = dict(zip(names, call.args, strict=False))
    for kw in call.keywords:
        if not kw.arg or kw.arg in args:
            reject(call, "expected distinct named arguments")
        args[kw.arg] = kw.value
    if set(args) != set(names):
        reject(call, "supply every declared field")
    return args


class Paths(ast.NodeTransformer):
    def __init__(self, shapes, params):
        self.shapes = shapes
        self.params = params

    @override
    def visit_Attribute(self, node):
        path = [node.attr]
        owner = node.value
        while isinstance(owner, ast.Attribute):
            path.append(owner.attr)
            owner = owner.value
        kind = self.params.get(key(owner))
        if kind in self.shapes and len(path) > 1:
            path.reverse()
            for step in path[:-1]:
                kind = self.shapes[kind].children.get(step)
                if kind not in self.shapes:
                    reject(node, "unknown record path")
            return ast.copy_location(
                ast.Attribute(owner, "$".join(path), node.ctx), node
            )
        return self.generic_visit(node)

    def flatten(self, kind, expr, prefix):
        shape = self.shapes[kind]
        if isinstance(expr, ast.Name) and self.params.get(expr.id) == kind:
            return [
                ast.keyword(
                    prefix + s.target.id, ast.Attribute(expr, s.target.id, ast.Load())
                )
                for s in shape.leaves
            ]
        if not isinstance(expr, ast.Call) or key(expr.func) != kind:
            reject(expr, "expected nested constructor or matching record")
        args = unpack(expr, shape)
        out = []
        for field, sub in shape.children.items():
            if sub:
                out.extend(self.flatten(sub, args[field], prefix + field + "$"))
            else:
                out.append(ast.keyword(prefix + field, self.visit(args[field])))
        return out

    @override
    def visit_Call(self, node):
        kind = key(node.func)
        if kind in self.shapes and any(self.shapes[kind].children.values()):
            node.keywords = self.flatten(kind, node, "")
            node.args = []
            return node
        return self.generic_visit(node)


def normalize(tree):
    shapes = {}
    views = {}
    for node in tree.body:
        if isinstance(node, ast.ClassDef) and (
            node.decorator_list or any(key(b) == "BaseModel" for b in node.bases)
        ):
            shape = Shape(node.name, {}, [])
            body = []
            for stmt in node.body:
                if isinstance(stmt, ast.AnnAssign) and isinstance(
                    stmt.target, ast.Name
                ):
                    name = stmt.target.id
                    child = key(stmt.annotation)
                    shape.children[name] = child if child in shapes else ""
                    if child in shapes:
                        if stmt.value is not None or name.startswith("_"):
                            reject(stmt, "expected required record fields")
                        for original in shapes[child].leaves:
                            leaf = deepcopy(original)
                            assert isinstance(leaf.target, ast.Name)
                            leaf.target.id = name + "$" + leaf.target.id
                            body.append(leaf)
                            shape.leaves.append(leaf)
                        continue
                    shape.leaves.append(stmt)
                body.append(stmt)
            shapes[node.name] = shape
            node.body = body
            if any(shape.children.values()):
                Paths(shapes, {"self": node.name}).visit(node)
        if isinstance(node, ast.FunctionDef):
            params = {arg.arg: key(arg.annotation) for arg in node.args.args}
            params["result"] = key(node.returns)
            if any(
                k in shapes and any(shapes[k].children.values())
                for k in params.values()
            ):
                Paths(shapes, params).visit(node)
            for arg in node.args.args:
                ann = arg.annotation
                if (
                    isinstance(ann, ast.Subscript)
                    and key(ann.value) == "list"
                    and key(ann.slice) in shapes
                ):
                    item = key(ann.slice)
                    views.setdefault(node.name, {})[arg.arg] = item
    ast.fix_missing_locations(tree)
    return shapes, views


def propagate(shapes, models):
    for kind, shape in shapes.items():
        for field, child in shape.children.items():
            if not child:
                continue
            for guard in models[child].guards:
                copy = deepcopy(guard)
                for x in ast.walk(copy):
                    if isinstance(x, ast.Attribute) and key(x.value) == "self":
                        x.attr = field + "$" + x.attr
                models[kind].guards.append(copy)


def validate(value, kind, info, namespace):
    from . import _check_field, _validate_record

    cls = namespace[kind]
    if type(value) is not cls:
        raise TypeError(f"expected exact {kind}")
    shape, model, projections = info.shapes[kind]
    raw = {}
    for field, child in shape.children.items():
        if not hasattr(value, field):
            raise TypeError(f"missing {field}")
        v = raw[field] = getattr(value, field)
        if child:
            validate(v, child, info, namespace)
        elif field in projections:
            Boundary(projections).encode(field, v, namespace)
        elif model[field].kind != "int | None" or v is not None:
            _check_field(field, v, model[field])
    return _validate_record(cls, raw)
