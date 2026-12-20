"""Project a resizing list to a length and any observable stack slots.

Aliases share registers. Bounds are checked before element evaluation and
before removal, including when the result is discarded.
"""

import ast
from dataclasses import replace

from . import python_ir as ir
from .schemas import Column, Layout
from .stack_window import Window, depth, slot
from .values import fail

LENGTH = "$length"


def resizes(body: ir.Block, inside=False) -> bool:
    for stmt in body:
        match stmt:
            case ir.Loop(body=steps):
                if resizes(steps, True):
                    return True
            case ir.Branch(_, yes, no):
                if resizes(yes, inside) or resizes(no, inside):
                    return True
            case ir.Store(_, None) | ir.Pop() if inside:
                return True
            case _:
                pass
    return False


def project(fn: ir.Definition) -> ir.Definition:
    info = fn.info

    def require(ok, line=fn.lineno):
        if not ok:
            fail(
                line,
                "resizing while requires one stable stack and scalar updates",
            )

    require(
        not (
            fn.callees
            or info.boolean
            or info.validate_call
            or info.validations
            or info.annotated
        )
    )
    require(all(t in ("int", "list[int]") for t in info.parameters.values()))
    require(
        all(
            not (p.guarded or p.exact or p.skip_if or p.when)
            for p in (*fn.requires, *fn.ensures)
        )
    )
    match fn.body:
        case (*prefix, ir.Loop() as loop, ir.Return() as returned):
            pass
        case _:
            fail(fn.lineno, "expected a terminal resizing while and a scalar return")

    roots = [k for k, t in info.parameters.items() if t == "list[int]"]
    require(len(roots) <= 1)
    root = roots[0] if roots else None
    aliases = set(roots)
    ints = {k for k, t in info.parameters.items() if t == "int"}
    start: ir.Scalar | None = None
    if root is not None:
        start = (
            info.list_size
            if info.list_size is not None
            else ir.Read(root + ".size", fn.lineno)
        )

    initial: list[ir.Scalar] = []
    if root is not None:
        initial = [
            ir.Read(f"{root}.{i}", fn.lineno)
            for i in range(
                info.list_size if info.list_size is not None else info.suffix
            )
        ]

    entry_reads = set()

    def original(key, line):
        require(-key <= len(initial), line)
        if type(start) is not int:
            require(info.suffix == 1 and not info.prefix, line)
            entry_reads.add(-key)
        return initial[key]

    def scalar(x, phase="body", names=None):
        match x:
            case int():
                return x
            case ir.Read(name, line):
                require(
                    name in ints
                    if names is None
                    else name in names
                    and (name == "result" or info.parameters.get(name) == "int"),
                    line,
                )
                return x
            case ir.Arithmetic(left, _, right):
                return replace(
                    x,
                    left=scalar(left, phase, names),
                    right=scalar(right, phase, names),
                )
            case ir.Item(ir.Read(name, line), key) | ir.Index(
                ir.Read(name, line), key, _, None
            ):
                require(type(key) is int and key < 0, line)
                if phase in ("pre", "post"):
                    require(
                        root is not None
                        and names is not None
                        and name in names
                        and name in (root, "old_" + root),
                        line,
                    )
                    if phase == "pre" or name != root:
                        return original(key, line)
                else:
                    require(name in aliases, line)
                    if phase == "setup":
                        return original(key, line)
                return ir.Read(slot(-key), line)
            case ir.Length(ir.Read(name, line)):
                if phase in ("body", "setup"):
                    require(name in aliases, line)
                else:
                    require(
                        root is not None
                        and names is not None
                        and name in names
                        and name in (root, "old_" + root),
                        line,
                    )
                    if phase == "pre" or name != root:
                        return start
                return ir.Read(LENGTH, line)
            case _:
                fail(fn.lineno, "a resizing loop cannot read or expose list elements")

    def test(c, phase="body", names=None):
        match c:
            case ir.Compare(a, _, b):
                return replace(
                    c, left=scalar(a, phase, names), right=scalar(b, phase, names)
                )
            case ir.Junction(_, parts):
                return replace(c, parts=tuple(test(t, phase, names) for t in parts))
            case ir.Negate(inner):
                return ir.Negate(test(inner, phase, names))
            case bool():
                return c
            case _:
                fail(fn.lineno, "unsupported list loop condition")

    setup = []
    if start is not None:
        setup.append(ir.Assign(LENGTH, start, fn.lineno))
    for stmt in prefix:
        if not isinstance(stmt, ir.Assign):
            fail(fn.lineno, "expected initializations before resizing while")
        name = stmt.name
        require(name not in aliases | ints, stmt.lineno)
        match stmt.value:
            case ir.Read(other) if other in aliases:
                aliases.add(name)
            case ir.Allocate(items):
                require(not aliases, stmt.lineno)
                initial = [scalar(item, "setup") for item in items]
                start = len(items)
                aliases.add(name)
                setup.append(ir.Assign(LENGTH, len(items), stmt.lineno))
            case _:
                setup.append(replace(stmt, value=scalar(stmt.value, "setup")))
                ints.add(name)
    require(aliases and set(loop.writes) <= ints - set(info.parameters))

    window = Window.plan(loop, returned, fn.ensures, start, info, root)
    setup.extend(window.initialize(initial, loop.lineno))

    def steps(body):
        for stmt in body:
            if not isinstance(stmt, ir.Pop):
                expr = stmt.test if isinstance(stmt, ir.Branch) else stmt
                if needed := depth(expr):
                    line = getattr(stmt, "lineno", loop.lineno)
                    yield ir.Assert(
                        (ir.Compare(needed, ast.LtE, ir.Read(LENGTH, line)),),
                        line,
                        "stack read bound",
                    )
            match stmt:
                case ir.Store(ir.Read(owner), None, value, line):
                    require(owner in aliases, line)
                    yield from window.push(scalar(value), line)
                    yield ir.Assign(
                        LENGTH, ir.Arithmetic(ir.Read(LENGTH, line), ast.Add, 1), line
                    )
                case ir.Pop(ir.Read(owner), dest, line, -1):
                    require(owner in aliases and (dest is None or dest in ints), line)
                    size = ir.Read(LENGTH, line)
                    yield ir.Assert(
                        (ir.Compare(0, ast.Lt, size),), line, "pop nonempty"
                    )
                    yield from window.pop(dest, line)
                    yield ir.Assign(LENGTH, ir.Arithmetic(size, ast.Sub, 1), line)
                case ir.Assign(name, value, line):
                    require(name in ints, line)
                    yield replace(stmt, value=scalar(value))
                case ir.Branch(cond, yes, no):
                    yield ir.Branch(test(cond), tuple(steps(yes)), tuple(steps(no)))
                case _:
                    fail(
                        loop.lineno,
                        "expected scalar steps, append or pop() in resizing while",
                    )

    invariants = tuple(test(c) for c in loop.invariant)
    size = ir.Read(LENGTH, loop.lineno)
    nonnegative = ir.Compare(0, ast.LtE, size)
    if not any(
        (
            c.op is ast.GtE
            and isinstance(c.left, ir.Read)
            and c.left.name == LENGTH
            and c.right == 0
        )
        or (
            c.op is ast.LtE
            and isinstance(c.right, ir.Read)
            and c.right.name == LENGTH
            and c.left == 0
        )
        for c in invariants
    ):
        invariants = (*invariants, nonnegative)
    if window.head:
        invariants = (*invariants, ir.Compare(window.head, ast.LtE, size))
    if window.limit is not None:
        invariants = (*invariants, ir.Compare(size, ast.LtE, window.limit))
    body = tuple(steps(loop.body))
    from .loop_certificates import writes

    registers = set(writes(body))
    if "$pending" in registers:
        setup.append(ir.Assign("$pending", 0, loop.lineno))
    projected = replace(
        loop,
        body=body,
        test=test(loop.test),
        invariant=invariants,
        measure=scalar(loop.measure),
        writes=tuple(sorted(registers)),
    )

    def contracts(preds, phase):
        for p in preds:
            claims = tuple(test(c, phase, p.names) for c in p.claims)
            yield replace(
                p,
                names=p.names
                | {LENGTH}
                | set(roots)
                | {slot(i) for i in range(1, window.width + 1)},
                claims=claims,
            )

    # Reify the implicit bounds of the source input layout as explicit
    # premises so the AnTT induction and the symbolic executor share them.
    bounds = tuple(
        ir.Compare(ir.Read(key, fn.lineno), op, n)
        for key, col in info.columns.items()
        for op, n in col.bounds
    )
    pre = tuple(contracts(fn.requires, "pre"))
    if bounds:
        pre = (ir.Predicate(frozenset(info.parameters), bounds, False, fn.lineno), *pre)
    post = tuple(contracts(fn.ensures, "post"))
    if entry_reads:
        assert start is not None
        projected = replace(
            projected,
            invariant=(
                *projected.invariant,
                ir.Compare(max(entry_reads), ast.LtE, start),
            ),
        )
    if window.exit:
        bounds = (ir.Compare(window.exit, ast.LtE, size),)
        post = (
            ir.Predicate(frozenset({LENGTH}), bounds, False, returned.lineno),
            *post,
        )
    layout = Layout(
        parameters={k: "int" for k in info.columns},
        columns={k: Column() for k in info.columns},
    )
    return replace(
        fn,
        info=layout,
        body=(*setup, projected, replace(returned, value=scalar(returned.value))),
        requires=pre,
        ensures=post,
    )


def certificates(fn, start, goals, split, first) -> list[str]:
    from .loop_cells import exit_certificates
    from .nested_certificates import Encoder

    scalar = project(fn)
    encoder = Encoder(scalar, start, goals, split, first)
    return exit_certificates(scalar, encoder, goals)
