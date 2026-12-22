"""Lower a closed Python module without importing it or executing its source."""

import ast
from copy import deepcopy
from dataclasses import replace
from itertools import islice

from . import models as projections
from . import python_ir as ir
from . import quantifiers
from ._cycles import in_order
from .expressions import comparisons, decision, predicate, read, scalar, subscript
from .loop_audit import audit_loops
from .primitives import SCALARS
from .schemas import (
    Column,
    Layout,
    Models,
    Project,
    declarations,
    layout,
    reject,
    validate_options,
)
from .source_expression import expression as source_expression
from .stack_translation import capture
from .symbolic import Function, Goal, analyze, comparison, constant, decisions

__all__ = [
    "Function",
    "Goal",
    "branches",
    "comparison",
    "constant",
    "lower",
    "translate",
]


def branches(node, env, derive):
    return decisions(decision(node), env, derive)


class Lowerer:
    def __init__(
        self,
        node: ast.FunctionDef,
        info: Layout,
        imported: set[str],
        requires: list[ir.Predicate],
    ):
        self.recursive = False
        self.requires = requires
        self.node = node
        self.info = info
        self.imported = imported
        self.locals = set(info.parameters) | set(info.records)
        self.callees: set[str] = set()
        self.written: set[str] = set()
        for n in ast.walk(node):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                if n.id in info.parameters and n.id in info.records:
                    reject(n, "cannot replace a model parameter")
                self.locals.add(n.id)
                self.written.add(n.id)
        if "len" in self.locals and any(
            isinstance(n, ast.Call)
            and isinstance(n.func, ast.Name)
            and n.func.id == "len"
            for n in ast.walk(node)
        ):
            reject(node, "len must be an unshadowed builtin")

    def value(self, node: ast.expr) -> ir.Scalar | ir.Call | ir.Index:
        match node:
            case ast.Call(
                func=ast.Attribute(value=ast.Name() as owner, attr="get"),
                args=[ast.Constant(value=str() as key), default],
                keywords=[],
            ):
                return ir.Index(read(owner), key, node.lineno, scalar(default))
            case ast.Subscript(value=ast.Name() as owner, slice=index):
                return ir.Index(read(owner), subscript(index), node.lineno)
            case ast.Call(func=ast.Name(id=name), keywords=[]) if name not in {
                *SCALARS,
                "len",
                "sum",
            }:
                if name in self.locals:
                    reject(node, "call must name an unshadowed checked function")
                if "." not in name:
                    self.callees.add(name)
                fields = frozenset(
                    n.id.partition(".")[0]
                    for arg in node.args
                    for n in ast.walk(arg)
                    if isinstance(n, ast.Name) and "." in n.id
                )
                args = tuple(
                    None
                    if isinstance(arg, ast.Constant) and arg.value is None
                    else scalar(arg)
                    for arg in node.args
                )
                return ir.Call(name, args, fields, node.lineno)
            case _:
                return scalar(node)

    def marker(self, item: ast.stmt, name: str) -> ast.expr:
        match item:
            case ast.Expr(
                value=ast.Call(func=ast.Name(id=key), args=[arg], keywords=[])
            ) if key == name:
                if key not in self.imported or key in self.locals:
                    reject(item, "loop marker must be an unshadowed import")
                return arg
            case _:
                reject(item, f"expected {name}(...)")

    def loop(self, stmt: ast.While) -> ir.Loop:
        if stmt.orelse or len(stmt.body) < 3:
            reject(stmt, "while needs invariant, decreases and a body without else")
        inv = self.marker(stmt.body[0], "invariant")
        measure = self.marker(stmt.body[1], "decreases")
        test = decision(stmt.test)
        if not isinstance(test, ir.Compare):
            reject(stmt, "while requires one comparison")
        writes = {
            n.id
            for item in stmt.body[2:]
            for n in ast.walk(item)
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
        }
        claims, universals = quantifiers.clauses(inv)
        return ir.Loop(
            test,
            claims,
            scalar(measure),
            self.block(stmt.body[2:], True),
            tuple(sorted(writes)),
            stmt.lineno,
            inv.lineno,
            measure.lineno,
            universals,
        )

    def match_cases(self, stmt: ast.Match, in_loop: bool) -> ir.Block:
        subject = stmt.subject
        if not isinstance(subject, ast.Name):
            reject(stmt, "match requires a simple input name")
        kind = self.info.parameters.get(subject.id)
        if kind not in {"int", "int | None"} or subject.id in self.written:
            reject(stmt, "match requires an unrebound int or optional int input")

        def test(pattern: ast.pattern) -> ir.Decision:
            match pattern:
                case ast.MatchSingleton(value=None) if kind == "int | None":
                    return ir.Compare(ir.Presence(read(subject), None), ast.Eq, 0)
                case ast.MatchValue(value=value) if kind == "int":
                    number = scalar(value)
                    if isinstance(number, int):
                        return ir.Compare(read(subject), ast.Eq, number)
                case ast.MatchOr(patterns=parts):
                    return ir.Junction(False, tuple(map(test, parts)), pattern.lineno)
                case _:
                    pass
            reject(stmt, "unsupported match pattern for input type")

        # Fold from the last case. Failed guards resume at the next case.
        tail: ir.Block = ()
        for index, case in reversed(list(enumerate(stmt.cases))):
            body = self.block(case.body, in_loop)
            match case.pattern:
                case ast.MatchAs(pattern=None, name=None):
                    if case.guard is None:
                        if index != len(stmt.cases) - 1:
                            reject(stmt, "unreachable case after wildcard")
                        tail = body
                        continue
                    condition = decision(case.guard)
                case pattern:
                    condition = test(pattern)
                    if case.guard is not None:
                        condition = ir.Junction(
                            True, (condition, decision(case.guard)), case.guard.lineno
                        )
            tail = (ir.Branch(condition, body, tail),)
        return tail

    def sequence(self, source: ast.expr) -> tuple[list[ir.Assign], list[ir.Scalar]]:
        def literal(expr: ast.expr) -> int:
            value = scalar(expr)
            if not isinstance(value, int):
                reject(expr, "expected literal integer bound")
            return value

        indices = slice(None)
        if isinstance(source, ast.Subscript) and isinstance(source.slice, ast.Slice):
            bounds = source.slice
            indices = slice(
                *(
                    literal(x) if x is not None else None
                    for x in (bounds.lower, bounds.upper, bounds.step)
                )
            )
            if indices.step == 0:
                reject(source, "zero slice step")
            source = source.value

        setup: list[ir.Assign] = []
        values: list[ir.Scalar] = []
        limit = 16
        match source:
            case ast.Call(func=ast.Name(id="range"), args=args, keywords=[]) if (
                1 <= len(args) <= 3
            ):
                if "range" in self.locals:
                    reject(source, "range must be an unshadowed builtin")
                params = [literal(arg) for arg in args]
                if len(params) == 3 and params[2] == 0:
                    reject(source, "zero range step")
                values.extend(islice(range(*params)[indices], limit + 1))
            case ast.Name(id=name) if self.info.parameters.get(name) == "list[int]":
                size = self.info.list_size
                if size is None or size > limit or name in self.written:
                    reject(
                        source,
                        "iteration needs a fixed input list of at most 16 elements",
                    )
                # Snapshotting is valid only when no alias can modify the list.
                for statement in self.node.body:
                    for n in ast.walk(statement):
                        if isinstance(n, ast.Subscript) and isinstance(
                            n.ctx, ast.Store
                        ):
                            reject(n, "input iteration requires a read-only list")
                        if isinstance(n, ast.Call) and not (
                            isinstance(n.func, ast.Name)
                            and n.func.id in {"len", "range"}
                        ):
                            reject(
                                n,
                                "input iteration excludes calls with possible effects",
                            )
                for i in range(size)[indices]:
                    temp = f"$item{source.lineno}_{source.col_offset}_{i}"
                    setup.append(
                        ir.Assign(
                            temp,
                            ir.Index(read(source), i, source.lineno),
                            source.lineno,
                        )
                    )
                    values.append(ir.Read(temp, source.lineno))
            case ast.Tuple(elts=items) | ast.List(elts=items):
                if len(items) > limit:
                    reject(source, "for literal exceeds 16 elements")
                # Python evaluates even the sliced-out elements before the first
                # iteration. A temporary cannot collide with a Python identifier.
                for i, item in enumerate(items):
                    name = f"$for{source.lineno}_{source.col_offset}_{i}"
                    setup.append(ir.Assign(name, scalar(item), item.lineno))
                    values.append(ir.Read(name, item.lineno))
                values = values[indices]
            case _:
                reject(
                    source,
                    "for requires literal range bounds or a fixed list or tuple",
                )
        if len(values) > limit:
            reject(source, "for exceeds 16 iterations")

        return setup, values

    def comprehension(self, name: str, expr: ast.ListComp) -> ir.Block:
        match expr.generators:
            case [
                ast.comprehension(
                    target=ast.Name(id=var), iter=source, ifs=[], is_async=0
                )
            ]:
                pass
            case _:
                reject(expr, "expected one synchronous comprehension without filters")
        setup, values = self.sequence(source)
        # The comprehension binding must not leak into the containing scope.
        element = deepcopy(expr.elt)
        temp = f"$bound{expr.lineno}_{expr.col_offset}"
        for node in ast.walk(element):
            if isinstance(node, ast.Name) and node.id == var:
                node.id = temp
        value = scalar(element)
        items: list[ir.Scalar] = []
        for i, item in enumerate(values):
            saved = f"{temp}_{i}"
            setup.append(ir.Assign(temp, item, expr.lineno))
            setup.append(ir.Assign(saved, value, expr.lineno))
            items.append(ir.Read(saved, expr.lineno))
        return (*setup, ir.Assign(name, ir.Allocate(tuple(items)), expr.lineno))

    def counted_loop(self, stmt: ast.For, bound: ast.Name) -> ir.Block:
        if (
            "range" in self.locals
            or self.info.parameters.get(bound.id) != "int"
            or bound.id in self.written
        ):
            reject(
                stmt, "dynamic range needs an unchanged integer input and builtin range"
            )
        if not isinstance(stmt.target, ast.Name) or stmt.orelse or len(stmt.body) < 2:
            reject(
                stmt, "dynamic range needs a target, invariant and body without else"
            )
        # A negative stop means an empty Python range. Never label it a
        # counterexample just because our induction budget needs a natural.
        if not any(
            (
                isinstance(c.left, ir.Read)
                and c.left.name == bound.id
                and c.op in (ast.GtE, ast.Gt, ast.Eq)
                and isinstance(c.right, int)
                and c.right >= 0
            )
            or (
                isinstance(c.right, ir.Read)
                and c.right.name == bound.id
                and c.op in (ast.LtE, ast.Lt, ast.Eq)
                and isinstance(c.left, int)
                and c.left >= 0
            )
            for pre in self.requires
            for c in pre.claims
        ):
            reject(stmt, "dynamic range requires an explicit nonnegative bound")
        index = stmt.target.id
        if (
            len(self.node.body) < 2
            or self.node.body[-2] is not stmt
            or not isinstance(self.node.body[-1], ast.Return)
            or any(
                isinstance(n, ast.Name) and n.id == index
                for n in ast.walk(self.node.body[-1])
            )
        ):
            reject(stmt, "dynamic range must precede a return independent of its index")
        writes = {
            n.id
            for item in stmt.body
            for n in ast.walk(item)
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)
        }
        if index in writes or index in self.info.parameters:
            reject(stmt, "dynamic range requires a separate read-only index")
        marker = self.marker(stmt.body[0], "invariant")
        body = self.block(stmt.body[1:], True)
        if not all(
            isinstance(step, ir.Assign)
            and isinstance(step.value, (int, ir.Arithmetic, ir.Read))
            for step in body
        ):
            reject(stmt, "dynamic range supports straight-line scalar assignments")
        line = stmt.lineno
        counter = read(stmt.target)
        rank = ir.Arithmetic(read(bound), ast.Sub, counter)
        update = ir.Assign(index, ir.Arithmetic(counter, ast.Add, 1), line)
        loop = ir.Loop(
            ir.Compare(rank, ast.Gt, 0),
            (
                ir.Compare(0, ast.LtE, rank),
                ir.Compare(0, ast.LtE, counter),
                *comparisons(marker),
            ),
            rank,
            (*body, update),
            tuple(sorted(writes | {index})),
            line,
            marker.lineno,
            line,
        )
        return (ir.Assign(index, 0, line), loop)

    def finite_loop(self, stmt: ast.For) -> ir.Block:
        if not isinstance(stmt.target, ast.Name):
            reject(stmt, "for requires one name as target")
        if any(
            isinstance(n, (ast.For, ast.While)) and n is not stmt
            for n in ast.walk(stmt)
        ):
            reject(stmt, "nested loops inside for are unsupported")

        setup, values = self.sequence(stmt.iter)

        def iteration(
            body: list[ast.stmt], rest: ir.Block, advance: ir.Block
        ) -> ir.Block:
            for item in reversed(body):
                match item:
                    case ast.Break():
                        rest = ()
                    case ast.Continue():
                        rest = advance
                    case ast.If() if any(
                        isinstance(n, (ast.Break, ast.Continue)) for n in ast.walk(item)
                    ):
                        rest = (
                            ir.Branch(
                                decision(item.test),
                                iteration(item.body, rest, advance),
                                iteration(item.orelse, rest, advance),
                            ),
                        )
                    case _:
                        rest = self.block([item]) + rest
            return rest

        tail = self.block(stmt.orelse)
        if not values:
            iteration(stmt.body, (), ())  # validate even unreachable syntax
        for value in reversed(values):
            tail = (ir.Assign(stmt.target.id, value, stmt.lineno),) + iteration(
                stmt.body, tail, tail
            )
        # Shared continuations are traversed once per branch by the encoders.
        pending = list(tail)
        for _ in range(1024):
            if not pending:
                return (*setup, *tail)
            instruction = pending.pop()
            if isinstance(instruction, ir.Branch):
                pending.extend(instruction.yes)
                pending.extend(instruction.no)
        reject(stmt, "expanded for exceeds instruction budget")

    def recursive_expression(self, expr, result):
        """Evaluate calls and indexed reads in Python's left-to-right order."""
        if isinstance(expr, ast.BinOp) and isinstance(
            expr.op, (ast.Add, ast.Sub, ast.Mult)
        ):
            left = self.recursive_expression(expr.left, result)
            right = self.recursive_expression(expr.right, result)
            if (
                isinstance(expr.op, ast.Mult)
                and not isinstance(left, int)
                and not isinstance(right, int)
            ):
                reject(expr, "multiplication requires one literal")
            return ir.Arithmetic(left, type(expr.op), right)
        if isinstance(expr, ast.Subscript) or (
            isinstance(expr, ast.Call)
            and isinstance(expr.func, ast.Name)
            and expr.func.id == self.node.name
        ):
            temp = f"$self{len(result)}"
            result.append(ir.Assign(temp, self.value(expr), expr.lineno))
            return ir.Read(temp, expr.lineno)
        return scalar(expr)

    def block(self, body: list[ast.stmt], in_loop: bool = False) -> ir.Block:
        result = []
        for stmt in body:
            line = stmt.lineno
            if (
                isinstance(stmt, ast.Return)
                and self.info.output.kind == "list[int]"
                and isinstance(stmt.value, ast.List)
            ):
                result.append(
                    ir.Assign(
                        "$result",
                        ir.Allocate(tuple(map(scalar, stmt.value.elts))),
                        line,
                    )
                )
                result.append(ir.Return(ir.Read("$result", line), line))
                continue
            if isinstance(stmt, ast.Return) and self.info.result_model is not None:
                model = self.info.result_model
                match stmt.value:
                    case ast.Call(func=ast.Name(id=key), args=[], keywords=kwargs) if (
                        key == model and model not in self.locals
                    ):
                        values = {k.arg: k.value for k in kwargs}
                        if values.keys() != self.info.result_fields.keys() or len(
                            kwargs
                        ) != len(values):
                            reject(stmt, "expected all model fields exactly once")
                        result.append(
                            ir.Construct(
                                model,
                                tuple(
                                    None
                                    if isinstance(x, ast.Constant) and x.value is None
                                    else scalar(x)
                                    for x in (
                                        values[n] for n in self.info.result_fields
                                    )
                                ),
                                line,
                            )
                        )
                        continue
                    case _:
                        reject(stmt, "expected a direct named model constructor")
            if (
                self.recursive
                and isinstance(stmt, ast.Return)
                and isinstance(stmt.value, ast.BinOp)
            ):
                expr = self.recursive_expression(stmt.value, result)
                result.append(ir.Return(expr, line))
                continue
            if (
                isinstance(stmt, (ast.Assign, ast.AnnAssign, ast.Expr, ast.Return))
                and isinstance(stmt.value, ast.Call)
                and isinstance(stmt.value.func, ast.Attribute)
                and stmt.value.func.attr == "pop"
            ):
                call = stmt.value
                match call:
                    case ast.Call(
                        func=ast.Attribute(value=ast.Name() as owner),
                        args=args,
                        keywords=[],
                    ) if (
                        not self.info.validations
                        and len(args) <= 1
                        and (
                            not in_loop
                            or (not isinstance(stmt, ast.Return) and not args)
                        )
                    ):
                        index = scalar(args[0]) if args else -1
                    case _:
                        reject(
                            stmt,
                            "expected pop() in while or one optional index outside",
                        )
                match stmt:
                    case (
                        ast.Assign(targets=[ast.Name(id=dest)])
                        | ast.AnnAssign(
                            target=ast.Name(id=dest), annotation=ast.Name(id="int")
                        )
                    ):
                        result.append(ir.Pop(read(owner), dest, line, index))
                    case ast.Expr():
                        result.append(ir.Pop(read(owner), None, line, index))
                    case ast.Return() if not self.info.boolean:
                        temp = f"$pop{line}_{stmt.col_offset}"
                        result.extend(
                            (
                                ir.Pop(read(owner), temp, line, index),
                                ir.Return(ir.Read(temp, line), line),
                            )
                        )
                    case _:
                        reject(stmt, "expected a scalar destination for pop")
                continue
            match stmt:
                case ast.Assign(
                    targets=[ast.Name(id=name)], value=ast.ListComp() as comp
                ) if not in_loop:
                    result.extend(self.comprehension(name, comp))
                case ast.Assign(
                    targets=[ast.Name(id=name)],
                    value=ast.Dict(keys=keys, values=values),
                ):
                    if in_loop:
                        reject(
                            stmt, "dictionary allocation inside while is unsupported"
                        )
                    entries = []
                    for key, value in zip(keys, values, strict=True):
                        if not isinstance(key, ast.Constant) or not isinstance(
                            key.value, str
                        ):
                            reject(stmt, "expected literal string dictionary keys")
                        entries.append((key.value, scalar(value)))
                    result.append(ir.Assign(name, ir.Mapping(tuple(entries)), line))
                case ast.Assign(
                    targets=[ast.Name(id=name)], value=ast.List(elts=items)
                ):
                    if in_loop:
                        reject(stmt, "list allocation inside while is unsupported")
                    result.append(
                        ir.Assign(name, ir.Allocate(tuple(map(scalar, items))), line)
                    )
                case ast.AnnAssign(
                    target=ast.Name(id=name),
                    annotation=ast.Name(id="int"),
                    value=ast.expr() as value,
                ):
                    result.append(ir.Assign(name, self.value(value), line))
                case ast.Assign(targets=[ast.Name(id=name)], value=value):
                    result.append(ir.Assign(name, self.value(value), line))
                case ast.AugAssign(
                    target=ast.Subscript(value=ast.Name() as owner, slice=sub) as dest,
                    op=op,
                    value=value,
                ) if in_loop or self.info.disjoint or self.info.refined:
                    key = subscript(sub)
                    if type(key) is not int:
                        # Load and store must use the same selected position.
                        rhs = scalar(value)
                        if isinstance(key, str) or not (
                            isinstance(op, (ast.Add, ast.Sub))
                            or (isinstance(op, ast.Mult) and type(rhs) is int)
                        ):
                            reject(stmt, "expected a linear integer list update")
                        result.append(ir.Store(read(owner), key, rhs, line, type(op)))
                        continue
                    expr = ast.copy_location(
                        ast.BinOp(left=dest, op=op, right=value), stmt
                    )
                    result.append(ir.Store(read(owner), key, scalar(expr), line))
                case ast.AugAssign(target=ast.Name() as dest, op=op, value=value):
                    expr = ast.copy_location(
                        ast.BinOp(left=dest, op=op, right=value), stmt
                    )
                    result.append(ir.Assign(dest.id, scalar(expr), line))
                case ast.Assign(
                    targets=[ast.Subscript(value=ast.Name() as owner, slice=index)],
                    value=value,
                ):
                    result.append(
                        ir.Store(read(owner), subscript(index), scalar(value), line)
                    )
                case ast.Expr(
                    value=ast.Call(
                        func=ast.Attribute(value=ast.Name() as owner, attr="append"),
                        args=[value],
                        keywords=[],
                    )
                ):
                    result.append(ir.Store(read(owner), None, scalar(value), line))
                case ast.Expr(value=ast.Call(func=ast.Name()) as expr):
                    call = self.value(expr)
                    if not isinstance(call, ir.Call):
                        reject(stmt, "expected a checked function call")
                    result.append(call)
                case ast.Pass():
                    continue
                case ast.Assert(test=test, msg=None):
                    result.append(ir.Assert(comparisons(test), line))
                case ast.If(test=test, body=yes, orelse=no):
                    result.append(
                        ir.Branch(
                            decision(test),
                            self.block(yes, in_loop),
                            self.block(no, in_loop),
                        )
                    )
                case ast.Match():
                    result.extend(self.match_cases(stmt, in_loop))
                case ast.For(
                    iter=ast.Call(
                        func=ast.Name(id="range"),
                        args=[ast.Name() as bound],
                        keywords=[],
                    )
                ) if not in_loop:
                    result.extend(self.counted_loop(stmt, bound))
                case ast.For() if not in_loop:
                    result.extend(self.finite_loop(stmt))
                case ast.While():
                    result.append(self.loop(stmt))
                case ast.Return(
                    value=ast.Call(
                        func=ast.Name(id="$abort"), args=[], keywords=[]
                    )
                ):
                    result.append(ir.Abort(line))
                case ast.Return(value=ast.IfExp(test=test, body=yes, orelse=no)):
                    # Preserve lazy evaluation, including checked calls in either arm.
                    result.append(
                        ir.Branch(
                            decision(test),
                            self.block(
                                [ast.copy_location(ast.Return(value=yes), yes)], in_loop
                            ),
                            self.block(
                                [ast.copy_location(ast.Return(value=no), no)], in_loop
                            ),
                        )
                    )
                case ast.Return(value=ast.expr() as value):
                    if (
                        self.info.boolean
                        and not self.info.validations
                        and not (
                            isinstance(value, ast.Call)
                            and isinstance(value.func, ast.Name)
                            and value.func.id not in {"any", "all"}
                        )
                    ):
                        result.append(ir.ReturnBool(decision(value), line))
                    else:
                        returned = self.value(value)
                        if self.info.validations and not isinstance(returned, ir.Call):
                            reject(stmt, "expected a checked boundary call")
                        result.append(ir.Return(returned, line))
                case _:
                    reject(stmt, "unsupported statement or mutation")
        return tuple(result)


def parameters(args: ast.arguments, node: ast.expr | ast.stmt) -> list[str]:
    if (
        args.posonlyargs
        or args.kwonlyargs
        or args.defaults
        or args.vararg
        or args.kwarg
    ):
        reject(node, "only simple positional parameters are supported")
    return [a.arg for a in args.args]


def configure_inputs(node: ast.FunctionDef, info: Layout, requires: list[ir.Predicate]):
    if any(pred.skip_if is not None for pred in requires):
        reject(node, "conditional guards are only supported on postconditions")
    for name, domain in info.parameters.items():
        if domain not in {"list[int]", "dict[str, int]", "int | None"}:
            continue
        if info.validations or info.validate_call:
            reject(
                node,
                "structured inputs require a direct function without Pydantic conversion",
            )
        if "old_" + name in info.parameters:
            reject(node, "ambiguous old_ parameter")
        if info.model_wp and not info.boolean and domain in {"list[int]", "int | None"}:
            info.columns[name] = info.refinements.get(name, Column(kind=domain))
            continue
        if domain == "list[int]":
            for pred in requires:
                for claim in pred.claims:
                    if claim.op is not ast.Eq:
                        continue
                    for length, n in (
                        (claim.left, claim.right),
                        (claim.right, claim.left),
                    ):
                        if (
                            isinstance(length, ir.Length)
                            and length.owner.name == name
                            and isinstance(n, int)
                        ):
                            if not 0 <= n <= 128:
                                reject(
                                    node, "fixed input length must be between 0 and 128"
                                )
                            if info.disjoint:
                                info.sizes[name] = n
                            else:
                                info.list_size = n
            size = info.sizes.get(name, info.list_size)
            if size is None:
                # A validated prefix has independent symbolic slots, even
                # for the shortest admitted list. Never assume disjointness
                # between a positive and a negative index on a short list.
                prefix = 0
                if (
                    name in info.refinements
                    and not any(p.universals for p in requires)
                    and node.decorator_list
                    and isinstance(node.decorator_list[0], ast.Name)
                    and node.decorator_list[0].id == "verified"
                ):
                    prefix = next(
                        (n for op, n in info.refinements[name].bounds if op is ast.GtE),
                        0,
                    )
                for deco in node.decorator_list:
                    if (
                        isinstance(deco, ast.Call)
                        and isinstance(deco.func, ast.Name)
                        and deco.func.id == "requires"
                    ):
                        for part in ast.walk(deco):
                            if (
                                isinstance(part, ast.Subscript)
                                and isinstance(part.value, ast.Name)
                                and part.value.id == name
                            ):
                                index = subscript(part.slice)
                                if (
                                    not isinstance(index, int)
                                    or not 0 <= index < prefix
                                ):
                                    reject(
                                        part,
                                        "precondition indexing requires a fixed list length or a verified min_length prefix",
                                    )
                # Keep both ends of a variable-size list. Short inputs where
                # these regions overlap are enumerated separately.
                for n in ast.walk(node):
                    if isinstance(n, ast.Subscript) and isinstance(
                        n.slice, (ast.Constant, ast.UnaryOp)
                    ):
                        key = subscript(n.slice)
                        if isinstance(key, int):
                            info.prefix = max(info.prefix, key + 1)
                            info.suffix = max(info.suffix, -key)
                if any(
                    isinstance(step, (ast.Assign, ast.AnnAssign))
                    and isinstance(step.value, ast.Call)
                    and isinstance(step.value.func, ast.Attribute)
                    and step.value.func.attr == "pop"
                    for loop in ast.walk(node)
                    if isinstance(loop, ast.While)
                    for step in ast.walk(loop)
                ):
                    info.suffix = max(info.suffix, 1)
                info.columns[f"{name}.size"] = Column(((ast.GtE, 0),))
            else:
                for i in range(size):
                    info.columns[f"{name}.{i}"] = Column()
                if not size:
                    info.columns[f"{name}.size"] = Column(((ast.Eq, 0),))
        elif domain == "dict[str, int]":
            keys = {
                n.value
                for n in ast.walk(node)
                if isinstance(n, ast.Constant) and isinstance(n.value, str)
            }
            info.map_keys = tuple(sorted(keys))


def pop_budget(body: ir.Block, callees: dict[str, int]) -> int:
    """Maximum tail reads consumed along a lowered path, including unrolled for."""
    count = 0
    for step in body:
        if isinstance(step, ir.Pop):
            count += 1
        elif isinstance(step, ir.Branch):
            count += max(pop_budget(step.yes, callees), pop_budget(step.no, callees))
        else:
            operation = step.value if isinstance(step, (ir.Assign, ir.Return)) else step
            if isinstance(operation, ir.Call):
                count += callees[operation.name]
    return count


def expand_inputs(
    node: ast.FunctionDef, info: Layout, dependencies: list[Layout], removals: int
):
    """A caller must observe every key or list position its callees can touch."""
    for name, domain in info.parameters.items():
        if domain == "list[int]" and info.list_size is None and name not in info.sizes:
            for target in dependencies:
                info.prefix = max(info.prefix, target.list_size or target.prefix)
                info.suffix = max(info.suffix, target.suffix)
            # Preserve every visible suffix position after successive removals.
            # Overestimate for local lists, aliases, and intervening appends.
            info.suffix += removals
            if info.prefix + info.suffix > 128:
                reject(node, "too many observable list positions across calls")
            for i in range(info.prefix + info.suffix):
                info.columns[f"{name}.{i}"] = Column()
        elif domain == "dict[str, int]":
            keys = set(info.map_keys)
            for target in dependencies:
                keys.update(target.map_keys)
            info.map_keys = tuple(sorted(keys))
            for i in range(len(keys)):
                info.columns[f"{name}.has{i}"] = Column(((ast.GtE, 0), (ast.LtE, 1)))
                info.columns[f"{name}.{i}"] = Column()
            info.columns[f"{name}.other"] = Column(((ast.GtE, 0),))


def integer_guard(value: ir.Scalar, info: Layout) -> bool:
    match value:
        case int():
            return True
        case ir.Read(name):
            return info.parameters.get(name) == "int"
        case ir.Arithmetic(a, _, b):
            return integer_guard(a, info) and integer_guard(b, info)
        case _:
            return False


def model_guards(model, name, project):
    for original in model.guards:
        test = deepcopy(original)
        for node in ast.walk(test):
            if isinstance(node, ast.Name) and node.id == "self":
                node.id = name
        yield from comparisons(project.visit(test))


def signature(
    node: ast.FunctionDef,
    imported: set[str],
    models: Models,
    boundary: projections.Boundary | None = None,
) -> ir.Definition:
    names = parameters(node.args, node)
    if not names or "result" in names or node.type_params:
        reject(node, "expected integer parameters, excluding the reserved name result")
    info = layout(node, models, imported)
    builtins = {
        n.func.id
        for n in ast.walk(node)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
    }
    info.routed = "$route" in builtins
    if info.routed:
        if (
            info.boolean
            or info.result_model is not None
            or not set(info.parameters.values()) <= {"int", *models}
        ):
            reject(node, "expected an integer outcome")
        info.model_wp = True
    info.summation = "sum" in builtins
    scalar_calls = bool(builtins & SCALARS.keys())
    if scalar_calls and "list[int]" not in info.parameters.values():
        info.model_wp = True
    requires: list[ir.Predicate] = []
    ensures: list[ir.Predicate] = []
    if info.ports and (
        len(info.ports) != 1
        or any("old_" + k in names for k in info.ports)
        or any(
            c.kind != "int"
            for c in (*info.columns.values(), *info.result_fields.values())
        )
    ):
        reject(node, "expected one Protocol and integer fields")
    # The straight-line arithmetic encoder also handles symbolic products.
    info.division = bool(boundary and boundary.product) or any(
        isinstance(n, (ast.FloorDiv, ast.Mod)) for n in ast.walk(node)
    )
    project = Project(info)
    for item in node.body[len(info.validations) :]:
        project.visit(item)
    validate_return = False
    for deco in node.decorator_list:
        match deco:
            case ast.Name(id="verified") if (
                deco is node.decorator_list[0] and "verified" in imported
            ):
                continue
            case (
                ast.Name(id="validate_call")
                | ast.Call(func=ast.Name(id="validate_call"), args=[])
            ) if (
                "validate_call" in imported
                and not info.validate_call
                and not requires
                and not ensures
            ):
                info.validate_call = True
                validate_return = validate_options(deco, imported)
            case ast.Call(
                func=ast.Name(id=kind), args=[ast.Lambda() as pred], keywords=[]
            ) if kind in ("requires", "ensures"):
                if kind not in imported:
                    reject(deco, "missing decorator import")
                allowed = set(names) | ({"result"} if kind == "ensures" else set())
                if kind == "ensures":
                    allowed.update(
                        "old_" + key
                        for key, domain in info.parameters.items()
                        if domain in {"list[int]", "dict[str, int]"}
                        or key in info.ports
                    )
                if set(parameters(pred.args, pred)) - allowed:
                    reject(pred, "unknown predicate parameter")
                project.visit(pred)
                if info.division and (
                    kind == "ensures" or (boundary and boundary.product)
                ):
                    if kind == "requires" and any(
                        isinstance(n, (ast.FloorDiv, ast.Mod)) for n in ast.walk(pred)
                    ):
                        reject(pred, "division in a precondition is unsupported")
                    (requires if kind == "requires" else ensures).append(
                        ir.Predicate(
                            frozenset(parameters(pred.args, pred)),
                            comparisons(pred.body, division=True),
                            False,
                            pred.lineno,
                        )
                    )
                    continue
                if quantifiers.quantified(pred.body):
                    quantifiers.validate_scope(pred)
                    match pred.body:
                        case ast.Compare(
                            left=ast.Name(id="result"),
                            ops=[ast.Eq()],
                            comparators=[
                                ast.Call(
                                    func=ast.Name(id="any" | "all" as operation)
                                ) as query
                            ],
                        ) if kind == "ensures" and info.boolean:
                            if "result" not in parameters(pred.args, pred) or any(
                                isinstance(n, ast.Name) and n.id == "result"
                                for n in ast.walk(query)
                            ):
                                reject(pred, "expected an independent any predicate")
                            ensures.append(
                                ir.Predicate(
                                    frozenset(parameters(pred.args, pred)),
                                    (),
                                    False,
                                    pred.lineno,
                                    exists=quantifiers.universal(
                                        query, builtin=operation
                                    ),
                                    counterexample=operation == "all",
                                )
                            )
                            continue
                        case _:
                            pass
                    claims, universals = quantifiers.clauses(pred.body)
                    (requires if kind == "requires" else ensures).append(
                        ir.Predicate(
                            frozenset(parameters(pred.args, pred)),
                            claims,
                            False,
                            pred.lineno,
                            universals=universals,
                        )
                    )
                    continue
                (requires if kind == "requires" else ensures).append(
                    predicate(pred, boolean=kind == "ensures" and info.boolean)
                )
            case _:
                reject(deco, "expected @requires or @ensures with a lambda")
    if (
        not info.boolean
        and set(info.parameters.values()) <= {"int", *info.records.values()}
        and any(
            isinstance(part, ast.Compare)
            and any(isinstance(op, (ast.In, ast.NotIn)) for op in part.ops)
            and isinstance(part.comparators[0], ast.Tuple)
            or isinstance(part, ast.BoolOp)
            and isinstance(part.op, ast.Or)
            and not isinstance(part.values[0], ast.UnaryOp)
            for marker in ast.walk(node)
            if isinstance(marker, ast.Call)
            and isinstance(marker.func, ast.Name)
            and marker.func.id in {"ensures", "requires", "invariant"}
            for part in ast.walk(marker)
        )
    ):
        info.model_wp = True
    if boundary:
        boundary.install(info, node.lineno, requires, ensures)
    refined = bool(info.annotated or info.output.bounds) and not info.validate_call
    info.refined = refined and not info.model_wp
    if refined:

        def refinement(name: str, col: Column) -> ir.Predicate:
            read = ir.Read(name, node.lineno)
            arg = ir.Length(read) if col.kind == "list[int]" else read
            return ir.Predicate(
                frozenset({name}),
                tuple(ir.Compare(arg, op, n) for op, n in col.bounds),
                False,
                node.lineno,
            )

        requires[:0] = [
            refinement(key, col) for key, col in info.refinements.items() if col.bounds
        ]
        if info.output.bounds:
            ensures.insert(0, refinement("result", info.output))
        # These bounds now live in the IR predicates. Keep the columns for admission.
        for key, col in info.refinements.items():
            if col.kind == "int":
                info.columns[key] = Column()
    if info.output.bounds and info.validate_call and not validate_return:
        reject(node, "Annotated return requires @validate_call(validate_return=True)")
    if info.validate_call and info.output.kind == "list[int]":
        reject(node, "use @verified for list results to preserve object identity")
    if any(models[v].methods for v in info.records.values()) and info.validations:
        reject(node, "cannot validate Protocol from raw data")
    if info.validations:
        if ensures or requires or info.output.bounds:
            reject(
                node,
                "put contracts on the checked function receiving the validated fields",
            )
    elif not ensures and not info.output.bounds and info.result_model is None:
        reject(node, "missing @ensures")
    result_checks: list[ir.Compare] = []
    if info.model_wp:
        if (
            info.validations
            or (info.boolean and not boundary)
            or info.output.kind != "int"
            or any(
                c.choices
                for c in (*info.columns.values(), *info.result_fields.values())
            )
            or any(
                k not in models
                and k != "int"
                and (info.boolean or k not in {"list[int]", "int | None"})
                for k in info.parameters.values()
            )
            or any(
                p.when
                or p.skip_if
                or (p.guarded and not info.boolean)
                or (p.universals and (not info.ports or p in ensures))
                for p in requires + ensures
            )
        ):
            reject(node, "expected direct numeric model contracts")
        for key, model in info.records.items():
            guards = tuple(model_guards(models[model], key, project))
            if guards:
                requires.append(
                    ir.Predicate(frozenset([key]), guards, False, node.lineno)
                )
        if info.result_model is not None:
            result_checks.extend(
                claim
                for key, col in info.result_fields.items()
                for claim in col.claims("result." + key, node.lineno)
            )
            result_checks.extend(
                model_guards(models[info.result_model], "result", project)
            )
    configure_inputs(node, info, requires)
    if any(p.when for p in requires):
        reject(node, "conditional implications are only supported as postconditions")
    for post in ensures:
        if post.when and (
            info.boolean
            or info.validate_call
            or info.validations
            or info.annotated
            or any(
                kind not in {"int", "list[int]", "dict[str, int]"}
                for kind in info.parameters.values()
            )
            or not all(
                integer_guard(value, info)
                for c in post.when
                for value in (c.left, c.right)
            )
        ):
            reject(node, "conditional guarantees require integer input guards")
        if post.skip_if is not None and isinstance(post.skip_if.left, ir.Presence):
            guard = post.skip_if.left
            name = guard.owner.name
            if name not in info.parameters and name.startswith("old_"):
                name = name[4:]
            expected = "int | None" if guard.key is None else "dict[str, int]"
            if info.parameters.get(name) != expected:
                reject(
                    node, "guard must test a declared optional integer or dictionary"
                )
    lowerer = Lowerer(node, info, imported, requires)
    statements = node.body[len(info.validations) :]
    rank = None
    if (
        statements
        and isinstance(statements[0], ast.Expr)
        and isinstance(statements[0].value, ast.Call)
        and isinstance(statements[0].value.func, ast.Name)
        and statements[0].value.func.id == "decreases"
    ):
        rank = scalar(lowerer.marker(statements[0], "decreases"))
        lowerer.recursive = True
        statements = statements[1:]
    if info.division:
        from .division_wp import lower as lower_division

        if (
            info.boolean
            or info.validate_call
            or info.records
            or rank is not None
            or set(info.parameters.values()) != {"int"}
            or any(p.universals for p in requires)
        ):
            reject(node, "division requires a direct integer function")
        body = lower_division(statements, lowerer)
    else:
        body = lowerer.block(statements)
    direct = (
        rank is not None
        or quantifiers.quantified(node)
        or info.summation
        or (scalar_calls and not info.model_wp)
        or (
            info.list_size is None
            and "list[int]" in info.parameters.values()
            and any(
                isinstance(stmt, ir.Loop)
                and any(
                    isinstance(v, ir.Assign)
                    and isinstance(v.value, ir.Index)
                    and isinstance(v.value.index, (ir.Read, ir.Arithmetic))
                    for v in stmt.body
                )
                for stmt in body
            )
        )
    )
    if quantifiers.quantified(node) and lowerer.locals & {"all", "range"}:
        reject(node, "quantifier builtin is shadowed")
    if info.division or info.refined or info.disjoint:
        if (
            info.records
            or info.validations
            or info.boolean
            or info.validate_call
            or rank is not None
            or any(p.skip_if or p.guarded or p.when for p in requires)
        ):
            reject(
                node, "expected a direct integer or collection program for refinements"
            )
        direct = True
    elif info.model_wp:
        if direct and not (
            info.ports
            and rank is None
            and not info.summation
            and any(p.universals for p in requires)
        ):
            reject(node, "unsupported calls in model constructor")
        direct = True
    elif direct:
        if (
            (info.boolean and not any(p.exists is not None for p in ensures))
            or info.validate_call
            or info.annotated
            or info.validations
            or not set(info.parameters.values()) <= {"int", "list[int]"}
            or any(p.skip_if or p.guarded or p.when for p in requires + ensures)
        ):
            reject(node, "expected plain integer and list contracts")
        if rank is not None and lowerer.callees - {node.name}:
            reject(node, "only direct self calls are supported in this WP fragment")
        if rank is not None and node.name not in lowerer.callees:
            reject(node, "function-level decreases requires a recursive call")

    first_line = node.decorator_list[0].lineno if node.decorator_list else node.lineno
    definition = ir.Definition(
        node.name,
        node.lineno,
        first_line,
        info,
        tuple(requires),
        tuple(ensures),
        body,
        frozenset(lowerer.callees - ({node.name} if rank is not None else set())),
        rank=rank,
        direct_wp=direct,
        result_checks=tuple(result_checks),
    )
    audited = replace(definition, while_audited=audit_loops(node, definition))
    if direct:
        return audited
    return replace(audited, source_step=capture(node, audited))


def lower(
    tree: ast.Module, *, external: dict[str, ir.Definition] | None = None
) -> tuple[ir.Definition, ...]:
    from .optional_imports import normalize

    tree = normalize(tree)
    builtins = {*SCALARS, "any", "sum", "isinstance"}
    used = {
        c.func.id
        for c in ast.walk(tree)
        if isinstance(c, ast.Call) and isinstance(c.func, ast.Name)
    } & builtins
    for node in ast.walk(tree):
        if (
            isinstance(node, (ast.ClassDef, ast.FunctionDef))
            and node.name in used
            or isinstance(node, ast.arg)
            and node.arg in used
            or isinstance(node, ast.Name)
            and isinstance(node.ctx, ast.Store)
            and node.id in used
        ):
            raise ValueError("expected unshadowed builtin")
        if isinstance(node, (ast.Global, ast.Nonlocal, ast.Import)) or (
            isinstance(node, ast.ImportFrom) and node not in tree.body
        ):
            reject(node, "unsupported scope change or import")
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id in {"eval", "exec", "__import__"}
        ):
            reject(node, "dynamic execution or import is unsupported")
    compile(tree, "<checked>", "exec")
    # Field projection rewrites our private copy. Callers can reuse their AST.
    external = external or {}
    from .control import attach, contexts

    private = deepcopy(tree)
    managers = contexts(private)
    from . import functional, records, row_lists, sums
    from .models.calls import stage_calls

    stage_calls(private, external)
    shapes, views = records.normalize(private)
    unions = sums.discover(private, shapes)
    maps = {
        n.name
        for n in private.body
        if isinstance(n, ast.FunctionDef) and functional.applies(n)
    }
    projected = {}
    boundaries = projections.project(
        private,
        skip=maps | unions.keys() | views.keys(),
        projected=projected,
        external=external,
    )
    imported, models, nodes = declarations(private, boundaries)
    attach(managers, models)
    records.propagate(shapes, models)
    if "range" in nodes.keys() | models.keys() and any(
        isinstance(n, (ast.For, ast.ListComp)) for n in ast.walk(tree)
    ):
        raise ValueError("range must be an unshadowed builtin in modules using for")
    # Validate the supported syntax and expansion budget first. The source
    # encoder reads the caller's unmodified AST, never the projected copy.
    originals = {
        stmt.name: stmt for stmt in tree.body if isinstance(stmt, ast.FunctionDef)
    }
    if quantifiers.quantified(tree) and {"all", "range"} & (
        nodes.keys() | models.keys()
    ):
        raise ValueError("quantifiers require unshadowed builtins")
    definitions = [
        row_lists.lower(node, imported, models, shapes, views[node.name], projected)
        if node.name in views
        else functional.lower(node, imported)
        if node.name in maps
        else sums.lower(node, imported, models, shapes, unions[node.name])
        if node.name in unions
        else signature(node, imported, models, boundaries.get(node.name))
        for node in nodes.values()
    ]
    for fn in definitions:
        info = fn.info
        info.views = views.get(fn.name, {})
        info.nested = {k for k, shape in shapes.items() if any(shape.children.values())}
        if info.views or info.nested or info.union:
            info.shapes = {
                k: (shape, models[k], projected.get(k, {}))
                for k, shape in shapes.items()
            }
            if info.union and any(projected.get(k) for k in info.union.kinds):
                raise ValueError("sum fields must be unprojected integers")
    definitions = [
        replace(fn, direct_wp=True) if fn.info.views else fn for fn in definitions
    ]
    ids = {fn.name: i for i, fn in enumerate(definitions)}
    edges = {}
    for i, fn in enumerate(definitions):
        if fn.callees - ids.keys() - external.keys():
            reject(nodes[fn.name], "call must name an unshadowed checked function")
        edges[i] = sorted(ids[name] for name in fn.callees if name in ids)
    ordered = []
    removals: dict[str, int] = {}
    for component in in_order(edges):
        index = component[0]
        fn = definitions[index]
        if len(component) > 1 or index in edges[index]:
            names = ", ".join(definitions[i].name for i in component)
            reject(nodes[fn.name], f"recursive contracts are unsupported ({names})")
        direct = [definitions[j] for j in edges[index] if definitions[j].direct_wp]
        direct.extend(external[k] for k in sorted(fn.callees & external.keys()))
        if direct:
            if (
                fn.info.validate_call
                or (fn.info.boolean and not any(p.exists for p in fn.ensures))
                or fn.rank is not None
            ):
                reject(nodes[fn.name], "expected a direct caller for refined contracts")
            fn.info.composed = True
            if (
                set(fn.info.parameters.values()) == {"int"}
                and not fn.info.refined
                and not fn.info.division
                and not fn.info.boolean
                and not fn.info.validations
                and any(d.info.model_wp or d.info.division for d in direct)
            ):
                fn.info.model_wp = True
            fn = replace(fn, direct_wp=True)
            definitions[index] = fn
        removals[fn.name] = (
            pop_budget(fn.body, removals)
            if not fn.direct_wp and "list[int]" in fn.info.parameters.values()
            else 0
        )
        expand_inputs(
            nodes[fn.name],
            fn.info,
            [definitions[i].info for i in edges[index]]
            + [external[k].info for k in sorted(fn.callees & external.keys())],
            removals[fn.name],
        )
        source = (
            None if fn.direct_wp else source_expression(originals[fn.name], originals)
        )
        if (
            fn.direct_wp
            and (fn.info.model_wp or fn.info.division)
            and not (
                fn.info.ports
                or fn.info.views
                or fn.info.union
                or fn.callees
                or fn.info.refined
                or fn.info.validations
                or fn.info.disjoint
            )
        ):
            from .source_expression import projected as projected_source

            source = projected_source(tree, originals[fn.name])
        ordered.append(replace(fn, source_expression=source))
    if len(ordered) != len(definitions):
        raise ValueError("incomplete function traversal")
    return (*external.values(), *ordered)


def translate(tree: ast.Module, *, derive=None, external=None) -> list[Function]:
    return analyze(lower(tree, external=external), derive=derive)
