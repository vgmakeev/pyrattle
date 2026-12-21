"""A single list of flat records, with a pointwise predicate and weighted folds."""

import ast
from dataclasses import dataclass, field

from . import python_ir as ir
from .records import key, unpack
from .schemas import Column, Layout, reject


@dataclass
class Rows:
    owner: str
    fields: tuple[str, ...]
    domain: list[ir.Compare] = field(default_factory=list)
    before: list[ir.Compare] = field(default_factory=list)
    after: list[ir.Compare] = field(default_factory=list)
    weights: dict[str, tuple[str, ir.Scalar]] = field(default_factory=dict)
    reads: dict[str, tuple[str, ir.Scalar, str]] = field(default_factory=dict)
    index: ir.Scalar | None = None
    values: tuple[ir.Scalar, ...] = ()


def lower(fn, imported, models, shapes, views, projected) -> ir.Definition:
    from .frontend import parameters

    params = parameters(fn.args, fn)
    if len(views) != 1 or fn.type_params or key(fn.returns) not in {"int", "bool"}:
        reject(fn, "expected one record list and an integer result")
    owner, kind = next(iter(views.items()))
    schema = models[kind]
    if projected.get(kind) or any(
        c.kind != "int" or c.choices for c in schema.values()
    ):
        reject(fn, "record folds require flat integer fields")
    if key(fn.returns) == "bool":
        return decision(fn, owner, schema, imported, models)
    old = "old_" + owner
    if {old, "result", "sum", "all", "len", kind} & set(params):
        reject(fn, "shadowed record-list binding")
    rows = Rows(owner, tuple(schema))
    info = Layout(rows=rows)
    for arg in fn.args.args:
        if arg.arg == owner:
            info.parameters[owner] = "list[int]"
            info.columns[owner + ".size"] = Column(((ast.GtE, 0),))
        elif key(arg.annotation) == "int":
            info.parameters[arg.arg] = "int"
            info.columns[arg.arg] = Column()
        else:
            reject(fn, "record-list siblings must be integers")
    for k, col in schema.items():
        info.columns["$" + k] = Column()
        rows.domain.extend(col.claims("$" + k, fn.lineno))

    def scalar(x, scope, *, item=None, mode="pre") -> ir.Scalar:
        match x:
            case ast.Constant(value=n) if type(n) is int:
                return n
            case ast.Name(id=n) if n in scope and n not in {owner, old}:
                return ir.Read(n, x.lineno)
            case ast.UnaryOp(op=ast.USub(), operand=y):
                return ir.Arithmetic(0, ast.Sub, scalar(y, scope, item=item, mode=mode))
            case ast.BinOp(
                left=a, op=ast.Add() | ast.Sub() | ast.Mult() as op, right=b
            ):
                return ir.Arithmetic(
                    scalar(a, scope, item=item, mode=mode),
                    type(op),
                    scalar(b, scope, item=item, mode=mode),
                )
            case ast.Attribute(value=ast.Name(id=n), attr=k) if (
                n == item and k in schema
            ):
                return ir.Read("$" + k, x.lineno)
            case ast.Call(
                func=ast.Name(id="len"), args=[ast.Name(id=n)], keywords=[]
            ) if n in {owner, old} & scope:
                return ir.Read(n + ".size", x.lineno)
            case ast.Call(
                func=ast.Name(id="sum"),
                args=[
                    ast.GeneratorExp(
                        elt=body,
                        generators=[
                            ast.comprehension(
                                target=ast.Name(id=v),
                                iter=ast.Name(id=n),
                                ifs=[],
                                is_async=0,
                            )
                        ],
                    )
                ],
                keywords=[],
            ) if mode != "pre" and n in {owner, old} & scope and v not in scope:
                weight = scalar(body, set(), item=v)
                label = f"$fold{len(rows.weights)}"
                rows.weights[label] = (n, weight)
                return ir.Read(label, x.lineno)
            case ast.Attribute(
                value=ast.Subscript(value=ast.Name(id=n), slice=i), attr=k
            ) if mode != "pre" and n in {owner, old} & scope and k in schema:
                label = f"$cell{len(rows.reads)}"
                rows.reads[label] = (n, scalar(i, scope - {old, owner, "result"}), k)
                return ir.Read(label, x.lineno)
            case _:
                reject(x, "expected row arithmetic, a field, length or weighted sum")

    def clauses(x, scope, item=None, mode="pre"):
        match x:
            case ast.BoolOp(op=ast.And(), values=parts):
                for part in parts:
                    yield from clauses(part, scope, item, mode)
            case ast.Call(
                func=ast.Name(id="all"),
                args=[
                    ast.GeneratorExp(
                        elt=pred,
                        generators=[
                            ast.comprehension(
                                target=ast.Name(id=v),
                                iter=ast.Name(id=n),
                                ifs=[],
                                is_async=0,
                            )
                        ],
                    )
                ],
                keywords=[],
            ) if item is None and n == owner and n in scope and v not in scope:
                target = rows.before if mode == "pre" else rows.after
                target.extend(clauses(pred, set(), v))
            case ast.Compare(left=a, ops=ops, comparators=bs):
                for op, b in zip(ops, bs, strict=True):
                    if not isinstance(
                        op, (ast.Lt, ast.Gt, ast.LtE, ast.GtE, ast.Eq, ast.NotEq)
                    ):
                        reject(x, "expected integer comparison")
                    yield ir.Compare(
                        scalar(a, scope, item=item, mode=mode),
                        type(op),
                        scalar(b, scope, item=item, mode=mode),
                    )
                    a = b
            case _:
                reject(x, "expected a row predicate")

    for guard in schema.guards:
        rows.domain.extend(clauses(guard, set(), "self"))
    pre, post = [], []
    for pos, d in enumerate(fn.decorator_list):
        match d:
            case ast.Name(id="verified") if not pos and "verified" in imported:
                continue
            case ast.Call(
                func=ast.Name(id="requires" | "ensures" as op),
                args=[ast.Lambda() as pred],
                keywords=[],
            ) if op in imported:
                scope = set(parameters(pred.args, pred))
                before = op == "requires"
                if scope - set(params) - (set() if before else {"result", old}):
                    reject(pred, "unknown row contract argument")
                claims = tuple(
                    clauses(pred.body, scope, mode="pre" if before else "post")
                )
                (pre if before else post).append(
                    ir.Predicate(frozenset(scope), claims, False, d.lineno)
                )
            case _:
                reject(d, "unsupported record-list decorator")
    if not post or not isinstance(fn.body[-1], ast.Return) or fn.body[-1].value is None:
        reject(fn, "expected a row-list return and contract")
    match fn.body[:-1]:
        case []:
            new = None
        case [
            ast.Expr(
                value=ast.Call(
                    func=ast.Attribute(value=ast.Name(id=n), attr="append"),
                    args=[new],
                    keywords=[],
                )
            )
        ] if n == owner:
            pass
        case [
            ast.Assign(
                targets=[ast.Subscript(value=ast.Name(id=n), slice=i)], value=new
            )
        ] if n == owner:
            rows.index = scalar(i, set(params) - {owner})
        case _:
            reject(fn, "expected a single row append or indexed assignment")
    if new is not None:
        if (
            not isinstance(new, ast.Call)
            or key(new.func) != kind
            or (new.args and not schema.frozen)
        ):
            reject(new, "expected a matching record constructor")
        fields = unpack(new, shapes[kind])
        rows.values = tuple(scalar(fields[k], set(params)) for k in schema)
    result = scalar(fn.body[-1].value, set(params), mode="return")
    return ir.Definition(
        fn.name,
        fn.lineno,
        fn.decorator_list[0].lineno,
        info,
        tuple(pre),
        tuple(post),
        (ir.Return(result, fn.body[-1].lineno),),
        frozenset(),
        direct_wp=True,
    )


def prepare(fn, symbols):
    """A nonempty witness can repeat a single row satisfying all pointwise facts."""
    from .effects import Frame
    from .symbolic import conditions
    from .values import comparison, constant

    rows = fn.info.rows
    size = symbols[rows.owner + ".size"]
    fn.inputs = conditions(
        tuple(c for p in fn.node.requires for c in p.claims), symbols
    )
    fn.admission_cases = [
        [comparison(size, ast.Eq, constant(0))],
        [
            comparison(size, ast.Gt, constant(0)),
            *conditions(tuple(rows.domain + rows.before), symbols),
        ],
    ]
    if rows.values:
        fn.frames = [Frame(resized=rows.index is None, arbitrary_index=True)]


def decision(fn, owner, schema, imported, models) -> ir.Definition:
    """Retain the existing single-column any/all witness rule for pure decisions."""
    from .frontend import signature

    if len(fn.body) != 1 or not isinstance(fn.body[0], ast.Return):
        reject(fn, "expected a pure quantified return")
    columns = set()
    for node in ast.walk(fn):
        if isinstance(node, ast.GeneratorExp) and len(node.generators) == 1:
            g = node.generators[0]
            if (
                key(g.iter) != owner
                or not isinstance(g.target, ast.Name)
                or g.target.id == owner
            ):
                reject(node, "expected a direct row generator")

            test = node.elt
            if not isinstance(test, ast.Compare) or len(test.ops) != 1:
                reject(test, "expected a field comparison")
            if (
                sum(
                    isinstance(x, ast.Name) and x.id == g.target.id
                    for x in ast.walk(test)
                )
                != 1
            ):
                reject(test, "expected one field")
            for part in [test.left, test.comparators[0]]:
                if (
                    isinstance(part, ast.Attribute)
                    and key(part.value) == g.target.id
                    and part.attr in schema
                ):
                    columns.add(part.attr)
                    if test.left is part:
                        test.left = part.value
                    else:
                        test.comparators[0] = part.value
                    break
            else:
                reject(test, "expected a row field")
    if len(columns) != 1:
        reject(fn, "expected one integer column for a Boolean fold")
    for a in fn.args.args:
        if a.arg == owner:
            a.annotation.slice = ast.Name("int", ast.Load())
    return signature(fn, imported, models, None)
