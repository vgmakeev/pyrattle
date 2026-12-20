"""Check fixed-list while loops by induction on their scalar cell values.

The symbolic executor keeps persistent list roots. Here we independently
resolve aliases to registers. At each exit AnTT checks the contract on the
actual return expression and the final registers, including untouched cells.
"""

import ast
from dataclasses import dataclass, replace
from typing import override

from . import python_ir as ir
from .certificates import OutsideFragment, assertion, integer, operands
from .control_certificates import paths
from .loop_certificates import assignments, writes
from .nested_certificates import Encoder, arrows, bind
from .schemas import Layout
from .values import comparison, constant

BOUNDS = {"index lower bound", "index upper bound"}


def require(ok):
    if not ok:
        raise OutsideFragment(
            "expected one fixed list, stable aliases and scalar loop indices"
        )


@dataclass
class Projection:
    definition: ir.Definition
    cells: dict[int, str]
    length: int


def project(fn: ir.Definition) -> Projection:
    info = fn.info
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
            not (p.when or p.guarded or p.skip_if or p.exact)
            for p in (*fn.requires, *fn.ensures)
        )
    )
    match fn.body:
        case (*prefix, ir.Loop() as loop, ir.Return() as returned):
            pass
        case _:
            raise OutsideFragment("expected a terminal list loop")
    aliases = {k for k, t in info.parameters.items() if t == "list[int]"}
    require(len(aliases) <= 1)
    owner = next(iter(aliases), None)
    scalar_inputs = {name: "int" for name in info.columns}
    originals: list[ir.Scalar] = []
    if owner is not None:
        require(info.list_size and info.list_size > 0)
        originals.extend(
            ir.Read(f"{owner}.{i}", fn.lineno) for i in range(info.list_size or 0)
        )
    cells: dict[int, str] = {}
    captured: dict[str, ir.Scalar] = {}

    def index(name, key, phase):
        require(type(key) is int and -len(originals) <= key < len(originals))
        require(
            name in aliases
            if phase == "body"
            else owner is not None and name in (owner, "old_" + owner)
        )
        return key % len(originals)

    def scalar(x, phase="body"):
        match x:
            case int():
                return x
            case ir.Read(name):
                require(name not in aliases)
                return captured.get(name, x) if phase == "body" else x
            case ir.Length(ir.Read(name)):
                require(
                    name in aliases
                    if phase == "body"
                    else owner and name in (owner, "old_" + owner)
                )
                return len(originals)
            case ir.Arithmetic(a, _, b):
                return replace(x, left=scalar(a, phase), right=scalar(b, phase))
            case ir.Item(ir.Read(name, line), key) | ir.Index(
                ir.Read(name), key, line, None
            ):
                i = index(name, key, phase)
                if (
                    phase == "pre"
                    or (phase == "post" and name != owner)
                    or i not in cells
                ):
                    return originals[i]
                return ir.Read(cells[i], line)
            case _:
                raise OutsideFragment("expected a scalar list expression")

    def test(t, phase="body"):
        match t:
            case ir.Compare(a, _, b):
                return replace(t, left=scalar(a, phase), right=scalar(b, phase))
            case ir.Negate(v):
                return ir.Negate(test(v))
            case ir.Junction(_, parts):
                return replace(t, parts=tuple(test(v) for v in parts))
            case bool():
                return t
            case _:
                raise OutsideFragment

    def predicates(preds, phase):
        return tuple(
            replace(p, claims=tuple(test(c, phase) for c in p.claims)) for p in preds
        )

    setup = []
    for stmt in prefix:
        if not isinstance(stmt, ir.Assign):
            raise OutsideFragment
        name = stmt.name
        require(
            name not in aliases and name not in info.parameters and name not in captured
        )
        match stmt.value:
            case ir.Read(other) if other in aliases:
                aliases.add(name)
            case ir.Allocate(items):
                require(not originals and not aliases and items)
                originals.extend(scalar(item) for item in items)
                aliases.add(name)
            case _:
                value = scalar(stmt.value)
                if name not in loop.writes:
                    captured[name] = value
                else:
                    setup.append(replace(stmt, value=value))
    require(
        originals
        and not set(loop.writes) & (aliases | set(info.parameters) | set(captured))
    )

    # Freeze the initial values. Never substitute a snapshot by a local which
    # will be overwritten in the body.
    def stable(x):
        if isinstance(x, ir.Read):
            return x.name in scalar_inputs
        if isinstance(x, ir.Arithmetic):
            return stable(x.left) and stable(x.right)
        return type(x) is int

    require(all(stable(x) for x in [*originals, *captured.values()]))

    def collect(block):
        for s in block:
            if isinstance(s, ir.Store):
                if isinstance(s.index, int):
                    touched = (index(s.owner.name, s.index, "body"),)
                else:
                    require(
                        s.owner.name in aliases
                        and s.index is not None
                        and not isinstance(s.index, str)
                    )
                    touched = range(len(originals))
                for i in touched:
                    cells[i] = f"\U0010ffffcell{i:03}"
            elif isinstance(s, ir.Branch):
                collect(s.yes)
                collect(s.no)
            elif isinstance(s, ir.Loop):
                collect(s.body)

    collect(loop.body)
    setup.extend(
        ir.Assign(k, originals[i], loop.lineno) for i, k in sorted(cells.items())
    )

    def select(owner, key, line, action):
        """Prove both limits before splitting the signed interval into singletons."""
        require(owner in aliases and not isinstance(key, str) and key is not None)
        size = len(originals)
        require(size <= 128)
        value = scalar(key)
        yield ir.Assert(
            (ir.Compare(-size, ast.LtE, value), ir.Compare(value, ast.Lt, size)), line
        )

        def partition(lo, hi):
            if hi == lo + 1:
                return action(lo % size)
            mid = (lo + hi) // 2
            return ir.Branch(
                ir.Compare(value, ast.Lt, mid),
                (partition(lo, mid),),
                (partition(mid, hi),),
            )

        yield partition(-size, size)

    def block(body):
        for s in body:
            match s:
                case ir.Store(ir.Read(name), key, rhs, line) if not isinstance(
                    key, int
                ):
                    yield from select(
                        name,
                        key,
                        line,
                        lambda i, op=s.augmented: ir.Assign(
                            cells[i],
                            scalar(rhs)
                            if op is None
                            else ir.Arithmetic(
                                ir.Read(cells[i], line), op, scalar(rhs)
                            ),
                            line,
                        ),
                    )
                case ir.Assign(name, ir.Index(owner, key, line, None)) if (
                    not isinstance(key, int)
                ):
                    require(name not in aliases and name not in captured)
                    yield from select(
                        owner.name,
                        key,
                        line,
                        lambda i, step=s: replace(
                            step, value=scalar(ir.Item(owner, i))
                        ),
                    )
                case ir.Store(ir.Read(name), key, rhs, line):
                    i = index(name, key, "body")
                    yield ir.Assign(cells[i], scalar(rhs), line)
                case ir.Assign(name, rhs):
                    require(name not in aliases and name not in captured)
                    yield replace(s, value=scalar(rhs))
                case ir.Branch(cond, yes, no):
                    yield ir.Branch(test(cond), tuple(block(yes)), tuple(block(no)))
                case ir.Loop():
                    steps = tuple(block(s.body))
                    layout = tuple(sorted(set(writes(steps))))
                    require(
                        tuple(k for k in layout if k not in cells.values()) == s.writes
                    )
                    yield replace(
                        s,
                        body=steps,
                        writes=layout,
                        test=test(s.test),
                        measure=scalar(s.measure),
                        invariant=tuple(test(c) for c in s.invariant),
                    )
                case _:
                    raise OutsideFragment("unsupported fixed-list loop operation")

    body = (*setup, *block((loop,)), replace(returned, value=scalar(returned.value)))
    projected = replace(
        fn,
        info=Layout(parameters=scalar_inputs, columns=info.columns),
        body=body,
        requires=predicates(fn.requires, "pre"),
        ensures=predicates(fn.ensures, "post"),
    )
    return Projection(projected, cells, len(originals))


def accesses(block, size):
    """Enumerate the explicit Python accesses, including shared branch tails."""
    for i, stmt in enumerate(block):
        match stmt:
            case ir.Branch(cond, yes, no):
                for truth, _ in paths(cond):
                    yield from accesses((yes if truth else no) + block[i + 1 :], size)
                return
            case ir.Loop(body=steps):
                yield from accesses(steps, size)
            case (
                ir.Store(_, index, _, line)
                | ir.Assign(_, ir.Index(_, index, line))
                | ir.Return(ir.Index(_, index, line))
            ):
                yield line, index
                if not isinstance(index, int):
                    for _ in range(2 * size):
                        yield from accesses(block[i + 1 :], size)
                    return
            case _:
                pass


def check_bounds(fn, goals, size):
    expected = []
    for line, index in accesses(fn.body, size):
        if not isinstance(index, int):
            expected.extend(
                [(line, "index lower bound", None), (line, "index upper bound", None)]
            )
            continue
        require(type(index) is int and -size <= index < size)
        expected.extend(
            [
                (
                    line,
                    "index lower bound",
                    comparison(constant(-size), ast.LtE, constant(index)),
                ),
                (
                    line,
                    "index upper bound",
                    comparison(constant(index), ast.Lt, constant(size)),
                ),
            ]
        )
    bounds = [(i, g) for i, g in enumerate(goals) if g.kind in BOUNDS]
    if len(bounds) != len(expected):
        raise ValueError("list loop bounds differ from the original accesses")
    dynamic = set()
    for (i, g), (line, kind, claim) in zip(bounds, expected, strict=True):
        if (line, kind) != (g.line, g.kind) or claim is not None and claim != g.claim:
            raise ValueError("list loop bounds differ from the original accesses")
        if claim is None:
            dynamic.add(i)
    if dynamic:
        from .symbolic import analyze

        if analyze((fn,))[0].goals != goals:
            raise ValueError("dynamic list loop obligations differ from IR")
    return dynamic


class CellEncoder(Encoder):
    dynamic: set[int]

    @override
    def cite(self, kind):
        # Literal bounds are independently checked against the fixed layout
        # below. Keep the original indices of all subsequent path theorems.
        while (
            self.index < len(self.goals)
            and self.goals[self.index].kind in BOUNDS
            and self.index not in self.dynamic
        ):
            self.index += 1
        if kind == "assertion":
            if self.index not in self.dynamic:
                raise ValueError("missing dynamic index bounds")
            kind = self.goals[self.index].kind
        return super().cite(kind)


def certificates(fn, start, goals, split, first) -> list[str]:
    projection = project(fn)
    dynamic = check_bounds(fn, goals, projection.length)
    scalar_fn = projection.definition
    encoder = CellEncoder(scalar_fn, start, goals, split, first)
    encoder.dynamic = dynamic
    return exit_certificates(scalar_fn, encoder, goals)


def exit_certificates(scalar_fn: ir.Definition, encoder: Encoder, goals) -> list[str]:
    *prefix, loop, returned = scalar_fn.body
    assert isinstance(loop, ir.Loop) and isinstance(returned, ir.Return)
    args = encoder.args
    pre = [assertion(c, args) for p in scalar_fn.requires for c in p.claims]
    env = assignments(prefix, args)
    outer = encoder.loop(loop, env, list(args.values()), pre)
    final = env | dict(zip(loop.writes, outer.registers, strict=True))
    assert isinstance(returned.value, (int, ir.Read, ir.Arithmetic))
    final["result"] = integer(returned.value, final)
    binders = " ".join([*args.values(), *(f"p{i}" for i in range(len(pre)))])
    # Each postcondition observes the same run with a different continuation.
    # Compare a-b to zero, so the motive can mention both final cells even
    # though the recursive evaluator has a single integer result.
    for p in scalar_fn.ensures:
        for c in p.claims:
            a, op, b = operands(c, final)
            sign = {ast.Lt: "<", ast.LtE: "≤", ast.Eq: "≡", ast.NotEq: "≢"}[op]
            lemma = encoder.declare(f"""{{name}} : (a b : ℤ) → a {sign} b → (a - b) {sign} (of_nat 0)
{{name}} a b h = omega linear""")
            cont = bind(outer.registers, f"({a} - {b})")
            cite = encoder.cite(f"ensures at line {p.lineno}")
            finish = bind(
                [*outer.registers, *outer.exit_facts], f"({lemma} {a} {b} {cite})"
            )
            motive = f"(λ r. r {sign} (of_nat 0))"
            encoder.declare(f"""-- Final list state for {scalar_fn.name}
{{name}} : ({" ".join(args.values())} : ℤ) → {arrows(pre)}({outer.run} {outer.start} {cont}) {sign} (of_nat 0)
{{name}} {binders} = {outer.theorem} {outer.start} {cont} {motive} {outer.evidence} {finish}""")
    if encoder.index != len(goals):
        raise ValueError("extra list loop obligations")
    return encoder.lines
