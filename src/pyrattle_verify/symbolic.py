"""Symbolic semantics over lowered instructions. Never inspect application ASTs."""

import ast
from dataclasses import dataclass, field

from . import length_loops
from . import python_ir as ir
from ._branch_rules import RULES
from .effects import Frame, apply_frame, check_effects, contract_view, shape, summarize
from .terms import Term
from .values import (
    Dictionary,
    Env,
    LocalList,
    Maybe,
    checked_value,
    collection,
    combine,
    comparison,
    constant,
    fail,
    input_shapes,
    inputs,
    number,
    post_state,
)


@dataclass
class Goal:
    line: int
    kind: str
    facts: list[Term]
    claim: Term
    result: Term | None = None

    @property
    def symbols(self) -> list[int]:
        return sorted(self.claim.symbols.union(*(f.symbols for f in self.facts)))


@dataclass
class Function:
    node: ir.Definition
    wp_start: int | None = None

    @property
    def names(self) -> list[str]:
        return list(self.node.info.columns)

    @property
    def info(self):
        return self.node.info

    inputs: list[Term] = field(default_factory=list)
    admission_cases: list[list[Term]] = field(default_factory=list)
    symbols: list[str] = field(default_factory=list)
    goals: list[Goal] = field(default_factory=list)
    frames: list[Frame] = field(default_factory=list)
    # Fresh call result -> postcondition index -> witnesses among earlier facts.
    call_guards: dict[int, dict[int, tuple[int, ...]]] = field(default_factory=dict)
    returns: list[tuple[tuple[Term, ...], Term]] = field(default_factory=list)


_TESTS: dict[type[ast.cmpop], str] = {
    ast.Eq: "eq",
    ast.NotEq: "eq",
    ast.Lt: "lt",
    ast.Gt: "lt",
    ast.LtE: "le",
    ast.GtE: "le",
}
_CLAIMS = {"eq": ast.Eq, "ne": ast.NotEq, "lt": ast.Lt, "le": ast.LtE}


def branch_fact(node: ir.Compare, env, holds, derive, check=None, *, indexed=False):
    """Encode a Python test, then use Rattle's claim for the chosen arm."""
    op = node.op
    left = number(node.left, env, check, predicate=indexed)
    right = number(node.right, env, check, predicate=indexed)
    if op in (ast.Gt, ast.GtE):
        left, right = right, left
    key = (_TESTS[op], not holds if op is ast.NotEq else holds)
    claim, swap = RULES[key] if derive is None else derive(key)
    if derive is not None and (claim, swap) != RULES[key]:
        raise ValueError("live Rattle claim differs from packaged rules")
    if swap:
        left, right = right, left
    return combine(left, _CLAIMS[claim], right)


def conditions(
    claims: tuple[ir.Compare, ...], env: Env, check=None, *, predicate=False
) -> list[Term]:
    return [
        comparison(
            number(c.left, env, check, predicate=predicate),
            c.op,
            number(c.right, env, check, predicate=predicate),
        )
        for c in claims
    ]


def contract(pred: ir.Predicate, values, check=None):
    env = {k: v for k, v in values.items() if k.partition(".")[0] in pred.names}
    if pred.guarded:
        result = env["result"]
        if result.value == 0:
            return [comparison(result, ast.Eq, constant(0))]
        if result.value != 1:
            fail(pred.lineno, "return implication expects a concrete boolean path")
    return conditions(pred.claims, env, check, predicate=True)


def preconditions(pred: ir.Predicate, env: Env) -> list[Term]:
    prior: list[Term] = []

    def check(line, kind, claim):
        if not any(c.value == claim.value for c in prior):
            fail(line, f"precondition must first establish {kind}")

    for claim in pred.claims:
        prior.extend(conditions((claim,), env, check, predicate=True))
    return prior


def decisions(node: ir.Decision, env, derive, checks=None, prefix=(), *, indexed=False):
    """Disjoint execution paths for short-circuit boolean decisions."""
    match node:
        case ir.Exists():
            raise ValueError("any requires direct WP")
        case bool(v):
            yield v, []
        case ir.Negate(operand):
            for truth, facts in decisions(
                operand, env, derive, checks, prefix, indexed=indexed
            ):
                yield not truth, facts
        case ir.Junction(proceed, parts, line):
            paths = [[]]
            for part in parts:
                if not paths:
                    break
                more = []
                for path in paths:
                    for truth, clauses in decisions(
                        part, env, derive, checks, (*prefix, *path), indexed=indexed
                    ):
                        if truth == proceed:
                            more.append(path + clauses)
                            if len(more) > 256:
                                fail(line, "too many boolean paths")
                        else:
                            yield truth, path + clauses
                paths = more
            for path in paths:
                yield proceed, path
        case ir.Compare():
            check = checks(list(prefix)) if checks is not None else None
            for holds in (True, False):
                yield (
                    holds,
                    [branch_fact(node, env, holds, derive, check, indexed=indexed)],
                )


def postconditions(predicates: tuple[ir.Predicate, ...], values: Env, derive, guards):
    """Instantiate proven postconditions on a particular post-call state.

    A guarded contract adds no facts about its consequent on the skipped arm.
    Safety of predicate lookups was itself proved by the callee.
    """
    paths: list[list[Term]] = [[]]
    for index, pred in enumerate(predicates):
        if pred.when and index not in guards:
            continue
        safety: list[Term] = []
        claims = contract(
            pred, values, lambda line, kind, claim, out=safety: out.append(claim)
        )
        if pred.skip_if is None:
            paths = [p + safety + claims for p in paths]
            continue
        if len(paths) > 128:
            fail(pred.lineno, "too many conditional postcondition paths")
        bound = {k: v for k, v in values.items() if k in pred.names}
        skip = branch_fact(pred.skip_if, bound, True, derive)
        take = branch_fact(pred.skip_if, bound, False, derive)
        paths = [p + [skip] for p in paths] + [
            p + [take] + safety + claims for p in paths
        ]
    return paths


def analyze(definitions: tuple[ir.Definition, ...], *, derive=None) -> list[Function]:
    available: dict[str, Function] = {}
    for definition in definitions:
        if not definition.callees <= available.keys() or definition.name in available:
            fail(
                definition.lineno,
                "expected distinct functions after all their dependencies",
            )
        fn = Function(definition)
        if not definition.direct_wp and length_loops.resizes(definition.body):
            projected = Function(length_loops.project(definition))
            execute(projected, available, derive)
            fn.inputs, fn.goals, fn.symbols = (
                projected.inputs,
                projected.goals,
                projected.symbols,
            )
            fn.returns = projected.returns
            fn.frames = [
                Frame(resized="list[int]" in definition.info.parameters.values())
            ]
        else:
            execute(fn, available, derive)
        available[definition.name] = fn
    return list(available.values())


def direct_inputs(fn: Function, base, symbols):
    """Collect effects and non-vacuity witnesses independently of the WP proof."""

    keys: set[str] = set()

    def stores(block):
        for step in block:
            if isinstance(step, ir.Store):
                if isinstance(step.index, str):
                    keys.add(step.index)
                else:
                    yield step.index is None
            elif isinstance(step, ir.Pop):
                yield True
            elif isinstance(step, ir.Call) or (
                isinstance(step, (ir.Assign, ir.Return))
                and isinstance(step.value, ir.Call)
            ):
                # Direct WP summaries describe final values, not a write log.
                # Include all reachable input cells in this conservative report.
                keys.update(fn.info.map_keys)
                yield True
            elif isinstance(step, ir.Loop):
                yield from stores(step.body)
            elif isinstance(step, ir.Branch):
                yield from stores(step.yes)
                yield from stores(step.no)

    changes = list(stores(fn.node.body))
    fn.frames = [
        Frame(
            keys=tuple(sorted(keys)),
            resized=any(changes),
            arbitrary_index=bool(changes),
        )
    ]
    qs = [q for p in fn.node.requires for q in p.universals]
    if not qs:
        return
    root = qs[0].owner
    if fn.info.parameters.get(root) != "list[int]" or any(
        q.owner != root or q.upper is not None for q in qs
    ):
        fail(fn.node.lineno, "expected a whole-list quantified precondition")
    pred = ir.Predicate(frozenset(), tuple(q.claim for q in qs), False, fn.node.lineno)

    def conditions_at(element):
        return preconditions(pred, base | {"$element": element})

    if fn.info.list_size is not None:
        # Other fixed-size premises may constrain individual slots.
        for i in range(fn.info.list_size):
            fn.inputs.extend(conditions_at(symbols[f"{root}.{i}"]))
        return
    # Only length and uniform predicates can constrain an arbitrary-length
    # list on entry. A constant list suffices as a nonempty witness.
    size = symbols[root if fn.info.model_wp else root + ".size"]
    fn.admission_cases = [
        [comparison(size, ast.Eq, constant(0))],
        [
            comparison(size, ast.Gt, constant(0)),
            *conditions_at(Term(f"x{len(fn.names)}", symbols=frozenset({0}))),
        ],
    ]


def prepare_inputs(fn: Function):
    if fn.info.maps:
        return {}
    symbols = {name: Term(f"x{i}") for i, name in enumerate(fn.names)}
    info = fn.info
    if info.rows:
        from .row_lists import prepare

        prepare(fn, symbols)
        return {}
    base = inputs(info, symbols)
    fn.inputs = [
        comparison(symbols[key], op, constant(n))
        for key, column in info.columns.items()
        for op, n in column.bounds
    ]
    if info.model_wp:
        # For read-only list fields the admission search needs only length.
        for key, column in info.columns.items():
            if column.kind == "list[int]":
                base[key] = LocalList((), symbols[key])
                fn.inputs.append(comparison(symbols[key], ast.GtE, constant(0)))
    for pre in fn.node.requires:
        # A partial lookup in a precondition must be protected earlier in
        # this same conjunction. Never assume the guard just to make it safe.
        env = {k: v for k, v in base.items() if k.partition(".")[0] in pre.names}
        fn.inputs.extend(preconditions(pre, env))

    if fn.node.direct_wp:
        direct_inputs(fn, base, symbols)
    return base


def execute(fn: Function, earlier: dict[str, Function], derive):
    base = prepare_inputs(fn)
    info = fn.info
    if fn.node.direct_wp:
        return

    def fresh(label):
        index = len(fn.symbols)
        fn.symbols.append(label)
        return Term(f"x{len(fn.names) + index}", symbols=frozenset({index}))

    def obligation(line, kind, facts, claim, result=None):
        if len(fn.goals) >= 256:
            fail(line, "too many proof obligations")
        fn.goals.append(Goal(line, kind, facts, claim, result))

    def checks(facts):
        return lambda line, kind, claim: obligation(line, kind, facts, claim)

    def evaluate(node, env, facts):
        return number(node, env, checks(facts))

    def call(node: ir.Call, env: Env, facts, in_loop):
        target = earlier[node.name]
        check_effects(target.node, target.frames, node.lineno, in_loop)
        if target.info.validations:
            fail(
                node.lineno,
                "external input boundaries cannot be called by checked functions",
            )
        if target.info.boolean and not info.validations:
            fail(node.lineno, "boolean calls are only supported as boundary handoffs")
        if len(node.args) != len(target.info.parameters):
            fail(node.lineno, "expected positional arguments matching the callee")
        if info.validations and target.info.boolean != info.boolean:
            fail(node.lineno, "boundary return type must match its target")
        args: Env = {}
        forwarded = set(node.forwarded)
        for (key, kind), arg in zip(
            target.info.parameters.items(), node.args, strict=True
        ):
            if arg is None:
                if kind != "int | None":
                    fail(node.lineno, "None requires an optional parameter")
                args[key] = Maybe(constant(0), constant(0))
            elif kind == "int | None":
                actual = env.get(arg.name) if isinstance(arg, ir.Read) else None
                args[key] = (
                    actual
                    if isinstance(actual, Maybe)
                    else Maybe(constant(1), evaluate(arg, env, facts))
                )
            elif kind in {"list[int]", "dict[str, int]"}:
                if not isinstance(arg, ir.Read):
                    fail(node.lineno, "pass a named collection")
                obj = collection(arg, env)
                if isinstance(obj, LocalList) != (kind == "list[int]"):
                    fail(node.lineno, "wrong collection type for checked call")
                args[key] = obj
            elif kind == "int":
                args[key] = evaluate(arg, env, facts)
                for op, bound in target.info.columns[key].bounds:
                    obligation(
                        node.lineno,
                        f"requires {target.node.name}.{key}",
                        facts,
                        comparison(args[key], op, constant(bound)),
                    )
            else:
                if not isinstance(arg, ir.Read) or info.records.get(arg.name) != kind:
                    fail(node.lineno, "expected a validated model of the declared type")
                forwarded.add(arg.name)
                for dest, source in zip(
                    target.info.names(key), info.names(arg.name), strict=True
                ):
                    args[dest] = env[source]
        if any(v["binding"] not in forwarded for v in info.validations):
            fail(node.lineno, "every validated model must reach the checked function")
        # No post-call facts may discharge a precondition of this call.
        for obj in args.values():
            if isinstance(obj, LocalList) and target.info.list_size is not None:
                n = target.info.list_size
                if obj.gap is not None and len(obj.items) < n:
                    fail(node.lineno, "incomplete fixed-size input at call")
                if obj.gap is not None or len(obj.items) != n:
                    # Establish the length before using an exact contract view.
                    obligation(
                        node.lineno,
                        f"requires {node.name}",
                        facts,
                        comparison(obj.length(), ast.Eq, constant(n)),
                    )
                    if len(obj.items) != n:
                        return
        entry = contract_view(args, target.info.list_size)
        for pred in target.node.requires:
            bound = {
                k: v for k, v in entry.items() if k.partition(".")[0] in pred.names
            }
            for claim in preconditions(pred, bound):
                obligation(node.lineno, f"requires {node.name}", facts, claim)
        if info.validations:
            yield None, env, facts
            return

        size = shape(target.info, args)
        frames = [f for f in target.frames if f.size == size]
        if not frames:
            # No normal return in this shape. Never silently drop a caller.
            obligation(
                node.lineno,
                f"normal return from {node.name}",
                facts,
                comparison(constant(0), ast.Lt, constant(0)),
            )
            return

        def symbol(label):
            return fresh(f"{node.name} {label} on line {node.lineno}")

        value = symbol("return")
        guards = {}
        # Guard expressions refer only to integer inputs. Establish them
        # before applying any changed collection slots or callee guarantees.
        if not (
            info.validate_call or info.validations or info.annotated or info.boolean
        ) and all(
            t in {"int", "list[int]", "dict[str, int]"}
            for t in info.parameters.values()
        ):
            for index, pred in enumerate(target.node.ensures):
                if pred.when:
                    needed = conditions(pred.when, entry, predicate=True)
                    if all(test in facts for test in needed):
                        guards[index] = tuple(facts.index(test) for test in needed)
        if guards:
            (slot,) = value.symbols
            fn.call_guards[slot] = guards
        bounds = [
            comparison(value, op, constant(n)) for op, n in target.info.output.bounds
        ]
        # Multiple possible frames are an overapproximation. A countermodel
        # choosing one of them is abstract unless reachability is established.
        choice = symbol("effect") if len(frames) > 1 else None
        for i, frame in enumerate(frames):
            updated, values = apply_frame(frame, args, env, symbol, node.lineno)
            values["result"] = value
            selected = (
                [] if choice is None else [comparison(choice, ast.Eq, constant(i))]
            )
            for post in postconditions(
                target.node.ensures,
                contract_view(values, target.info.list_size),
                derive,
                guards,
            ):
                yield value, updated, facts + bounds + selected + post

    def indices(index: ir.Scalar, size: int, line, env, facts):
        # Prove both bounds before restricting the continuation to valid slots.
        value = evaluate(index, env, facts)
        obligation(
            line,
            "index lower bound",
            facts,
            comparison(constant(-size), ast.LtE, value),
        )
        obligation(
            line, "index upper bound", facts, comparison(value, ast.Lt, constant(size))
        )
        if isinstance(index, int):
            if -size <= index < size:
                yield index % size, facts
            return
        if size > 128:
            fail(line, "too many symbolic index paths")
        for i in range(-size, size):
            yield i % size, facts + [comparison(value, ast.Eq, constant(i))]

    def expression(node, env, facts):
        if isinstance(node, ir.Index):
            obj = collection(node.owner, env)
            if isinstance(obj, Dictionary) and isinstance(node.index, str):
                if node.default is not None:
                    fallback = evaluate(node.default, env, facts)
                    entry = obj.entry(node.index)
                    for flag, value in ((1, entry.value), (0, fallback)):
                        yield (
                            value,
                            facts + [comparison(entry.present, ast.Eq, constant(flag))],
                        )
                    return
                yield (
                    checked_value(
                        obj.entry(node.index),
                        node.lineno,
                        "dictionary key present",
                        checks(facts),
                    ),
                    facts,
                )
                return
            if not isinstance(obj, LocalList) or isinstance(node.index, str):
                fail(
                    node.lineno, "expected integer list index or string dictionary key"
                )
            obj.require_known(node.index, node.lineno)
            for i, path in indices(node.index, len(obj.items), node.lineno, env, facts):
                yield obj.items[i], path
        else:
            yield evaluate(node, env, facts), facts

    def store(stmt: ir.Store, env, facts, in_loop):
        item = number(stmt.value, env, checks(facts), predicate=in_loop)
        old = collection(stmt.owner, env)

        def replace(updated):
            return {k: updated if v is old else v for k, v in env.items()}

        if isinstance(old, Dictionary) and isinstance(stmt.index, str):
            yield replace(old.write(stmt.index, item)), facts
            return
        if not isinstance(old, LocalList) or isinstance(stmt.index, str):
            fail(
                stmt.lineno,
                "expected integer list index or literal string dictionary key",
            )
        if stmt.index is not None:
            old.require_known(stmt.index, stmt.lineno)
        cells = old.items
        positions = (
            [(len(cells), facts)]
            if stmt.index is None
            else indices(stmt.index, len(cells), stmt.lineno, env, facts)
        )
        for i, path in positions:
            value = (
                item
                if stmt.augmented is None
                else combine(cells[i], stmt.augmented, item)
            )
            updated = LocalList(
                cells[:i] + (value,) + cells[i + 1 :], old.gap, old.prefix
            )
            yield replace(updated), path

    def stores(body):
        for stmt in body:
            if isinstance(stmt, ir.Store):
                yield stmt
            elif isinstance(stmt, ir.Branch):
                yield from stores(stmt.yes)
                yield from stores(stmt.no)
            elif isinstance(stmt, ir.Loop):
                yield from stores(stmt.body)

    def loop(stmt: ir.Loop, env, facts):
        inv = stmt.invariant
        for claim in conditions(inv, env, predicate=True):
            obligation(stmt.invariant_line, "invariant entry", facts, claim)
        head = env.copy()
        for name in stmt.writes:
            if not isinstance(env.get(name), Term):
                fail(
                    stmt.lineno,
                    "initialize all loop variables as integers before while",
                )
            head[name] = fresh(f"line {stmt.lineno} loop head {name}")
        # A loop may execute zero times. Forget every potentially written
        # slot at the head, including writes hidden behind branches or aliases.
        touched: dict[LocalList, set[int]] = {}
        for mutation in stores(stmt.body):
            obj = collection(mutation.owner, env)
            index = mutation.index
            if (
                not isinstance(obj, LocalList)
                or obj.gap is not None
                or index is None
                or isinstance(index, str)
                or (
                    isinstance(index, int)
                    and not -len(obj.items) <= index < len(obj.items)
                )
            ):
                fail(
                    mutation.lineno,
                    "while writes require in-range literal indices on fixed lists",
                )
            slots = touched.setdefault(obj, set())
            if isinstance(index, int):
                slots.add(index % len(obj.items))
            else:
                # A computed write may reach any slot through any alias.
                slots.update(range(len(obj.items)))
        if touched and set(stmt.writes) & info.parameters.keys():
            fail(
                stmt.lineno,
                "initialize separate local counters before mutating a list in while",
            )
        for obj, indices_written in touched.items():
            cells = list(obj.items)
            for i in sorted(indices_written):
                cells[i] = fresh(f"line {stmt.lineno} loop head slot {i}")
            updated = LocalList(tuple(cells), obj.gap, obj.prefix)
            head = {k: updated if v is obj else v for k, v in head.items()}
        known = facts + conditions(inv, head, predicate=True)
        active = known + [branch_fact(stmt.test, head, True, derive, indexed=True)]
        rank = number(stmt.measure, head, predicate=True)
        obligation(
            stmt.measure_line,
            "measure nonnegative",
            active,
            comparison(constant(0), ast.LtE, rank),
        )

        def back_edge(after, path):
            for claim in conditions(inv, after, predicate=True):
                obligation(stmt.invariant_line, "invariant preservation", path, claim)
            obligation(
                stmt.measure_line,
                "strict decrease",
                path,
                comparison(number(stmt.measure, after, predicate=True), ast.Lt, rank),
            )

        walk(stmt.body, head.copy(), active, back_edge)
        return head, known + [branch_fact(stmt.test, head, False, derive, indexed=True)]

    def finish(line, results, env):
        for result, path in results:
            if info.validations:
                continue
            # Save execution paths before adding postcondition-specific premises.
            fn.returns.append((tuple(path), result))
            frame = summarize(original, env, line)
            if frame not in fn.frames:
                fn.frames.append(frame)
            for op, bound in info.output.bounds:
                obligation(
                    line,
                    "return Field",
                    path,
                    comparison(result, op, constant(bound)),
                    result,
                )
            for pred in fn.node.ensures:
                values = post_state(original, env, result)
                if length_loops.LENGTH in env:
                    values.update(
                        (key, value)
                        for key, value in env.items()
                        if key == length_loops.LENGTH or key.startswith("$tail")
                    )
                guarded = path
                if pred.when:
                    bound = {k: v for k, v in values.items() if k in pred.names}
                    guarded = path + conditions(
                        pred.when, bound, checks(path), predicate=True
                    )
                if pred.skip_if is not None:
                    guard_env = {k: v for k, v in values.items() if k in pred.names}
                    guarded = path + [
                        branch_fact(pred.skip_if, guard_env, False, derive)
                    ]
                if pred.exact and result.value == 0:
                    # Rejection is justified only when the full specification
                    # cannot hold on this short-circuit path.
                    bound = {
                        k: v
                        for k, v in values.items()
                        if k.partition(".")[0] in pred.names
                    }
                    claims = conditions(
                        pred.claims, bound, checks(path), predicate=True
                    )
                    obligation(
                        line,
                        f"ensures reverse at line {pred.lineno}",
                        path + claims,
                        comparison(result, ast.Eq, constant(1)),
                        result,
                    )
                    continue
                for claim in contract(pred, values, checks(guarded)):
                    obligation(
                        line, f"ensures at line {pred.lineno}", guarded, claim, result
                    )

    visits = 0

    def walk(body: ir.Block, env, facts, on_end=None):
        nonlocal visits
        visits += 1
        if visits > 2048:
            fail(fn.node.lineno, "too many execution paths")
        for idx, stmt in enumerate(body):
            match stmt:
                case ir.Construct():
                    fail(stmt.lineno, "model construction requires direct WP")
                case ir.Assign(name, ir.Allocate(items)):
                    env[name] = LocalList(
                        tuple(evaluate(item, env, facts) for item in items)
                    )
                case ir.Assign(name, ir.Mapping(entries)):
                    data = {
                        key: Maybe(constant(1), evaluate(value, env, facts))
                        for key, value in entries
                    }
                    env[name] = Dictionary(data, constant(0))
                case ir.Assign(name, ir.Read(source)) if isinstance(
                    env.get(source), (LocalList, Dictionary, Maybe)
                ):
                    if on_end is not None:
                        fail(
                            stmt.lineno, "structured alias inside while is unsupported"
                        )
                    env[name] = env[source]
                case ir.Assign(name, ir.Index() as index):
                    for element, path in expression(index, env, facts):
                        walk(body[idx + 1 :], {**env, name: element}, path, on_end)
                    return
                case ir.Assign(_, ir.Call() as invocation) | (ir.Call() as invocation):
                    for value, updated, path in call(
                        invocation, env, facts, on_end is not None
                    ):
                        if isinstance(stmt, ir.Assign):
                            updated[stmt.name] = value
                        walk(body[idx + 1 :], updated, path, on_end)
                    return
                case ir.Assign(
                    name, (int() | ir.Arithmetic() | ir.Read() | ir.Length()) as value
                ):
                    env[name] = number(
                        value, env, checks(facts), predicate=on_end is not None
                    )
                case ir.Assign():
                    fail(stmt.lineno, "invalid assignment")
                case ir.Pop(owner, target, line, index):
                    obj = collection(owner, env)
                    if not isinstance(obj, LocalList) or on_end is not None:
                        fail(
                            line,
                            "pop requires an integer list outside while",
                        )
                    if index == -1:
                        obj.require_known(index, line)
                        obligation(
                            line,
                            "pop nonempty",
                            facts,
                            comparison(constant(0), ast.Lt, obj.length()),
                        )
                        if not obj.items:
                            return
                        positions = [(len(obj.items) - 1, facts)]
                    else:
                        if obj.gap is not None:
                            fail(line, "indexed pop requires a fixed list length")
                        positions = indices(index, len(obj.items), line, env, facts)
                    for slot, path in positions:
                        updated = LocalList(
                            obj.items[:slot] + obj.items[slot + 1 :],
                            obj.gap,
                            obj.prefix,
                        )
                        after = {k: updated if v is obj else v for k, v in env.items()}
                        if target is not None:
                            after[target] = obj.items[slot]
                        walk(body[idx + 1 :], after, path, on_end)
                    return
                case ir.Store():
                    for after, path in store(stmt, env, facts, on_end is not None):
                        walk(body[idx + 1 :], after, path, on_end)
                    return
                case ir.Assert():
                    claims = conditions(stmt.claims, env, checks(facts), predicate=True)
                    for claim in claims:
                        obligation(stmt.lineno, stmt.kind, facts, claim)
                    facts = facts + claims
                case ir.Branch(test, yes, no):
                    rest = body[idx + 1 :]
                    for truth, path in decisions(
                        test, env, derive, checks, facts, indexed=on_end is not None
                    ):
                        walk(
                            (yes if truth else no) + rest,
                            env.copy(),
                            facts + path,
                            on_end,
                        )
                    return
                case ir.Loop():
                    env, facts = loop(stmt, env, facts)
                case ir.Abort():
                    return
                case ir.ReturnBool():
                    finish(
                        stmt.lineno,
                        (
                            (constant(int(truth)), facts + path)
                            for truth, path in decisions(
                                stmt.test, env, derive, checks, facts
                            )
                        ),
                        env,
                    )
                    return
                case ir.Return(ir.Call() as invocation):
                    for value, updated, path in call(
                        invocation, env, facts, on_end is not None
                    ):
                        finish(stmt.lineno, [(value, path)], updated)
                    return
                case ir.Return():
                    finish(stmt.lineno, expression(stmt.value, env, facts), env)
                    return
        if on_end is None:
            fail(fn.node.lineno, "every path needs a return")
        on_end(env, facts)

    for original, partition in input_shapes(base):
        walk(fn.node.body, original.copy(), fn.inputs + partition)
