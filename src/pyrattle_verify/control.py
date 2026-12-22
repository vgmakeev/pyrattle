"""Resolve statically typed exceptions before projecting protocol method calls."""

import ast
from copy import deepcopy

from .schemas import reject


def contexts(tree):
    errors = {}
    managers = {}
    protocols: set[str] = set()
    for node in tree.body[:]:
        if not isinstance(node, ast.ClassDef) or len(node.bases) != 1:
            continue
        base = ast.unparse(node.bases[0])
        if base == "Exception":
            if (
                node.keywords
                or node.decorator_list
                or node.type_params
                or node.name in errors
                or len(node.body) != 1
                or not isinstance(node.body[0], ast.Pass)
            ):
                reject(node, "expected a plain Exception subclass")
            errors[node.name] = len(errors) + 1
            tree.body.remove(node)
        if base != "Protocol":
            continue
        protocols.add(node.name)
        for method in node.body[:]:
            if not isinstance(method, ast.FunctionDef):
                continue
            match method.decorator_list:
                case [ast.Call(func=ast.Name(id="context"), args=[], keywords=opts)]:
                    actions = {
                        kw.arg: kw.value.value
                        for kw in opts
                        if isinstance(kw.value, ast.Constant)
                        and type(kw.value.value) is str
                    }
                    if (
                        set(actions) != {"enter", "commit", "rollback"}
                        or len(opts) != 3
                        or ast.unparse(method.args) != "self"
                        or method.returns is None
                        or ast.unparse(method.returns) != "AbstractContextManager[None]"
                        or ast.unparse(method.body) != "..."
                        or method.name.startswith("_")
                        or method.name in managers.get(node.name, {})
                    ):
                        reject(
                            method,
                            "expected context(enter=..., commit=..., rollback=...) on a nullary context factory",
                        )
                    managers.setdefault(node.name, {})[method.name] = actions
                    node.body.remove(method)
                case _:
                    pass
    if managers:
        imports = {
            (s.module, a.name)
            for s in tree.body
            if isinstance(s, ast.ImportFrom)
            for a in s.names
        }
        if (
            not {
                ("pyrattle_verify", "context"),
                ("contextlib", "AbstractContextManager"),
            }
            <= imports
        ):
            raise ValueError("missing context imports")
    if errors or managers:
        reserved = set(errors) | {"Exception", "context", "AbstractContextManager"}
        for part in ast.walk(tree):
            if (
                isinstance(part, (ast.ClassDef, ast.FunctionDef))
                and part.name in reserved
                or isinstance(part, ast.arg)
                and part.arg in reserved
                or isinstance(part, ast.Name)
                and isinstance(part.ctx, ast.Store)
                and part.id in reserved
                or isinstance(part, ast.alias)
                and part.name in errors
            ):
                raise ValueError("shadowed exception or context binding")
    port_helpers = {
        fn.name
        for fn in tree.body
        if isinstance(fn, ast.FunctionDef)
        and any(
            arg.annotation and ast.unparse(arg.annotation) in protocols
            for arg in fn.args.args
        )
    }
    for fn in tree.body:
        if isinstance(fn, ast.FunctionDef) and any(
            isinstance(x, (ast.Try, ast.Raise, ast.With)) for x in ast.walk(fn)
        ):
            ports = {
                arg.arg: managers.get(ast.unparse(arg.annotation), {})
                for arg in fn.args.args
                if arg.annotation
            }
            port_params = {
                arg.arg
                for arg in fn.args.args
                if arg.annotation and ast.unparse(arg.annotation) in protocols
            }
            fn.body = Flow(errors, ports, port_params, port_helpers).lower(
                fn.body, [], {}, []
            )
    ast.fix_missing_locations(tree)
    return managers


def attach(managers, models):
    for name, entries in managers.items():
        model = models[name]
        for factory, actions in entries.items():
            if factory in model or factory in model.methods:
                raise ValueError("duplicate context method")
            for action in actions.values():
                method = model.methods.get(action)
                if method is None or method.args or method.result != "None":
                    raise ValueError(
                        "context hooks need zero-argument Protocol contracts returning None"
                    )
        model.contexts = entries


class Flow:
    """Thread normal, return and exceptional continuations through a bounded AST."""

    def __init__(self, errors, ports, port_params=(), port_helpers=()):
        self.errors = errors
        self.ports = ports
        self.port_params = set(port_params)
        self.port_helpers = set(port_helpers)
        self.budget = 512

    def _has_port_call(self, node: ast.AST) -> bool:
        for part in ast.walk(node):
            if not isinstance(part, ast.Call):
                continue
            match part.func:
                case ast.Attribute(value=ast.Name(id=owner)) if (
                    owner in self.port_params
                ):
                    return True
                case ast.Name(id=name) if name in self.port_helpers:
                    return True
                case _:
                    pass
        return False

    def lower(self, body, normal, handlers, cleanup, abort_cleanup=()):
        if not body:
            return deepcopy(normal)
        self.budget -= 1
        stmt, *tail = body
        if self.budget < 0:
            reject(stmt, "exception expansion exceeds budget")

        def after():
            return self.lower(tail, normal, handlers, cleanup, abort_cleanup)

        def route(tag, success, failure):
            test = ast.Call(ast.Name("$route", ast.Load()), [ast.Constant(tag)], [])
            return [
                ast.copy_location(
                    ast.If(test, deepcopy(success), deepcopy(failure)), stmt
                )
            ]

        match stmt:
            case ast.If():
                if handlers and self._has_port_call(stmt.test):
                    reject(
                        stmt,
                        "Protocol call inside try/except may raise into the handler; move adapter calls outside try",
                    )
                rest = after()
                return [
                    ast.copy_location(
                        ast.If(
                            stmt.test,
                            self.lower(
                                stmt.body, rest, handlers, cleanup, abort_cleanup
                            ),
                            self.lower(
                                stmt.orelse, rest, handlers, cleanup, abort_cleanup
                            ),
                        ),
                        stmt,
                    )
                ]
            case ast.Raise(
                exc=ast.Call(
                    func=ast.Name(id=key),
                    args=[] | [ast.Constant(value=str())],
                    keywords=[],
                ),
                cause=None,
            ) if key in self.errors:
                if key in handlers:
                    return route(self.errors[key], [], handlers[key])
                if abort_cleanup:
                    abort_stmt = ast.copy_location(
                        ast.Return(ast.Call(ast.Name("$abort", ast.Load()), [], [])),
                        stmt,
                    )
                    return route(self.errors[key], [], [*abort_cleanup, abort_stmt])
                reject(stmt, "unhandled explicit exception")
            case ast.Try(finalbody=[]):
                rest = after()
                local = handlers.copy()
                seen = set()
                for arm in stmt.handlers:
                    if (
                        not isinstance(arm.type, ast.Name)
                        or arm.type.id not in self.errors
                        or arm.name
                        or arm.type.id in seen
                    ):
                        reject(stmt, "expected distinct typed exception handlers")
                    seen.add(arm.type.id)
                    local[arm.type.id] = self.lower(
                        arm.body, rest, handlers, cleanup, abort_cleanup
                    )
                success = self.lower(
                    stmt.orelse, rest, handlers, cleanup, abort_cleanup
                )
                return self.lower(
                    stmt.body, route(0, success, []), local, cleanup, abort_cleanup
                )
            case ast.With(
                items=[
                    ast.withitem(
                        context_expr=ast.Call(
                            func=ast.Attribute(value=ast.Name(id=owner), attr=key),
                            args=[],
                            keywords=[],
                        ),
                        optional_vars=None,
                    )
                ]
            ):
                actions = self.ports.get(owner, {}).get(key)
                if not actions:
                    reject(stmt, "use a declared Protocol context")
                if handlers:
                    reject(
                        stmt,
                        "Protocol context inside try/except may raise into the handler; place with outside try",
                    )

                def hook(event):
                    method = ast.Attribute(
                        ast.Name(owner, ast.Load()), actions[event], ast.Load()
                    )
                    return ast.copy_location(ast.Expr(ast.Call(method, [], [])), stmt)

                commit = hook("commit")
                success = route(0, [commit, *after()], [])
                local = {k: [hook("rollback"), *v] for k, v in handlers.items()}
                local_abort = [hook("rollback"), *abort_cleanup]
                return [
                    hook("enter"),
                    *self.lower(
                        stmt.body, success, local, [commit, *cleanup], local_abort
                    ),
                ]
            case ast.Return(value=ast.expr() as value):
                if handlers and self._has_port_call(stmt):
                    reject(
                        stmt,
                        "Protocol call inside try/except may raise into the handler; move adapter calls outside try",
                    )
                if not cleanup:
                    return [stmt]
                temp = f"$return{self.budget}"
                save = ast.Assign([ast.Name(temp, ast.Store())], value)
                end = ast.Return(ast.Name(temp, ast.Load()))
                return [
                    ast.copy_location(save, stmt),
                    *route(0, [*cleanup, ast.copy_location(end, stmt)], []),
                ]
            case ast.Assign() | ast.Expr() | ast.Assert():
                if handlers and self._has_port_call(stmt):
                    reject(
                        stmt,
                        "Protocol call inside try/except may raise into the handler; move adapter calls outside try",
                    )
                return [stmt, *after()]
            case ast.Pass():
                return after()
            case _:
                reject(stmt, "unsupported control transfer in exception region")
