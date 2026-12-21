"""Recognize optional contract imports without interpreting the fallback."""

import ast
from typing import NoReturn

# Names with the same role can share a previously validated implementation.
ROLES = {
    "verified": "identity",
    "requires": "factory",
    "ensures": "factory",
    "context": "factory",
    "invariant": "statement",
    "decreases": "statement",
    "Ghost": "marker",
}


def _identity(node):
    return (
        isinstance(node, ast.Lambda)
        and len(node.args.posonlyargs + node.args.args) == 1
        and not node.args.defaults
        and not node.args.kwonlyargs
        and isinstance(node.body, ast.Name)
        and node.body.id == (node.args.posonlyargs + node.args.args)[0].arg
    )


def _safe_signature(fn):
    # Even unused defaults, annotations and generic bounds must be inert.
    allowed = (ast.Name, ast.Load, ast.Constant, ast.Subscript, ast.Tuple, ast.List)
    return all(
        isinstance(n, allowed + (ast.arguments, ast.arg, ast.TypeVar))
        and (
            not isinstance(n, ast.Subscript)
            or isinstance(n.value, ast.Name)
            and n.value.id in {"Callable", "tuple", "list", "dict", "type", "Optional"}
        )
        for root in [fn.args, fn.returns, *fn.type_params]
        if root is not None
        for n in ast.walk(root)
    ) and all(
        isinstance(d, ast.Constant)
        for d in [*fn.args.defaults, *[v for v in fn.args.kw_defaults if v is not None]]
    )


def _noop(role, args, body):
    if role == "statement":
        return body is None or isinstance(body, ast.Constant) and body.value is None
    if role == "factory":
        return _identity(body)
    if role != "identity":
        return False
    positional = args.posonlyargs + args.args
    if positional and isinstance(body, ast.Name):
        return body.id == positional[0].arg
    if not args.vararg or positional or not isinstance(body, ast.IfExp):
        return False
    name = args.vararg.arg
    return (
        _identity(body.body)
        and ast.unparse(body.test) == f"not {name} or not callable({name}[0])"
        and ast.unparse(body.orelse) == f"{name}[0]"
        and all(a.arg != "callable" for a in ast.walk(args) if isinstance(a, ast.arg))
    )


def _accepts(name, args):
    """Match the positional marker or keyword-only context invocation."""
    expected = {"enter", "commit", "rollback"} if name == "context" else set()
    positional = args.posonlyargs + args.args
    required = len(positional) - len(args.defaults)
    count = 0 if expected else 1
    if any(a.arg not in expected for a in positional[count:required]) or (
        count > len(positional) and args.vararg is None
    ):
        return False
    if any(
        a.arg not in expected and default is None
        for a, default in zip(args.kwonlyargs, args.kw_defaults, strict=True)
    ):
        return False
    return args.kwarg is not None or expected <= {
        a.arg for a in args.args + args.kwonlyargs
    }


def _fallback(node, defined):
    match node:
        case ast.ClassDef(
            name="Ghost",
            bases=[],
            keywords=[],
            decorator_list=[],
            type_params=[],
            body=[item],
        ) if (
            isinstance(item, ast.Pass)
            or isinstance(item, ast.Expr)
            and isinstance(item.value, ast.Constant)
            and item.value.value is Ellipsis
        ):
            return "Ghost", None
        case ast.FunctionDef(name=name, decorator_list=[], body=[stmt]) if (
            _safe_signature(node) and _accepts(name, node.args)
        ):
            if (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Constant)
                and stmt.value.value is Ellipsis
                and ROLES.get(name) == "statement"
            ):
                return name, node.args
            if isinstance(stmt, (ast.Pass, ast.Return)) and _noop(
                ROLES.get(name), node.args, getattr(stmt, "value", None)
            ):
                return name, node.args
        case ast.Assign(targets=[ast.Name(id=name)], value=value):
            if isinstance(value, ast.Name):
                if name == "Ghost" and value.id == "object":
                    return name, None
                if (
                    value.id in defined
                    and defined[value.id] is not None
                    and ROLES.get(name) == ROLES[value.id]
                    and _accepts(name, defined[value.id])
                ):
                    return name, defined[value.id]
            if (
                isinstance(value, ast.Lambda)
                and not any([value.args.defaults, value.args.kwonlyargs])
                and _accepts(name, value.args)
                and _noop(ROLES.get(name), value.args, value.body)
            ):
                return name, value.args
        case _:
            pass
    return None, None


def _guard(block: ast.Try, used: set[str]):
    def fail(node) -> NoReturn:
        raise ValueError(
            f"line {node.lineno}: invalid optional pyrattle_verify import or no-op fallback"
        )

    if block.orelse or block.finalbody or len(block.handlers) != 1:
        fail(block)
    handler = block.handlers[0]
    if (
        handler.name is not None
        or handler.type is None
        or ast.unparse(handler.type)
        not in {
            "ImportError",
            "ModuleNotFoundError",
            "(ImportError, ModuleNotFoundError)",
            "(ModuleNotFoundError, ImportError)",
        }
    ):
        fail(handler)
    names = set()
    for stmt in block.body:
        if (
            not isinstance(stmt, ast.ImportFrom)
            or stmt.module != "pyrattle_verify"
            or stmt.level
        ):
            fail(stmt)
        for entry in stmt.names:
            if (
                entry.asname is not None
                or entry.name not in ROLES
                or entry.name in names
            ):
                fail(stmt)
            names.add(entry.name)
    defined = {}
    for stmt in handler.body:
        name, signature = _fallback(stmt, defined)
        if name not in names or name in defined:
            fail(stmt)
        defined[name] = signature
    if (used & names) - defined.keys():
        fail(handler)


def normalize(tree: ast.Module) -> ast.Module:
    """Keep original nodes, source locations and bytes for tools, edits and receipts."""
    if not any(isinstance(stmt, (ast.Try, ast.TryStar)) for stmt in tree.body):
        return tree
    compile(tree, "<checked>", "exec")
    used = {
        n.id
        for n in ast.walk(tree)
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
    }
    body = []
    imports = True
    for i, stmt in enumerate(tree.body):
        if not i and ast.get_docstring(tree) is not None:
            continue
        if isinstance(stmt, (ast.Try, ast.TryStar)):
            if not imports or isinstance(stmt, ast.TryStar):
                raise ValueError(
                    f"line {stmt.lineno}: expected optional import in the import section"
                )
            _guard(stmt, used)
            body.extend(stmt.body)
        else:
            imports &= isinstance(stmt, ast.ImportFrom)
            body.append(stmt)
    return ast.Module(body=body, type_ignores=tree.type_ignores)


def parse(source: str) -> ast.Module:
    return normalize(ast.parse(source))


def typed_source(source: str) -> str:
    """Give ty the checked import branch, preserving all other source lines.

    A fallback lambda otherwise makes imported decorators erase precise
    signatures in callers. Line numbers, comments outside guards and raw
    source hashes must not depend on this typing view.
    """
    if "try" not in source:
        return source
    tree = ast.parse(source)
    if normalize(tree) is tree:
        return source
    lines = source.replace("\r\n", "\n").replace("\r", "\n").split("\n")
    for block in tree.body:
        if isinstance(block, ast.Try):
            assert block.end_lineno is not None
            imports = [ast.unparse(stmt) for stmt in block.body]
            lines[block.lineno - 1 : block.end_lineno] = imports + [""] * (
                block.end_lineno - block.lineno + 1 - len(imports)
            )
    return "\n".join(lines)
