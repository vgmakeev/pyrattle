"""Certify observable integer state by replaying IR updates on persistent roots.

Paths are combined using elimination on the actual Boolean tests. A call to a
previously checked function is expanded on the caller's current
roots. Abstract return and frame binders are instantiated with concrete terms.
"""

import ast
from dataclasses import dataclass, replace

from . import python_ir as ir
from .certificates import OutsideFragment
from .effects import Frame, shape, summarize
from .terms import Term
from .values import Dictionary, LocalList, comparison, constant, inputs, number


@dataclass(frozen=True)
class CertifiedState:
    fn: ir.Definition
    frames: tuple[Frame, ...]


@dataclass(frozen=True)
class Proof:
    claim: str
    evidence: str


def require(ok):
    if not ok:
        raise OutsideFragment


def substitute(env, before, after):
    for key, obj in env.items():
        if obj is before:
            env[key] = after


class Replay:
    def __init__(self, fn, start, goals, first, available):
        self.fn = fn
        self.start = start
        self.goals = goals
        self.first = first
        self.available = available
        self.index = 0
        self.symbols = []
        self.lines: list[str] = []
        self.choose = None
        self.steps = 0
        self.frames: list[Frame] = []
        self.columns = {key: Term(f"x{i}") for i, key in enumerate(fn.info.columns)}
        self.args = " ".join(x.antt for x in self.columns.values())
        self.initial = inputs(fn.info, self.columns)
        self.pre = [
            comparison(self.columns[key], op, constant(n)).antt
            for key, column in fn.info.columns.items()
            for op, n in column.bounds
        ]
        self.pre.extend(self.requires(fn, self.initial))

    def requires(self, fn, env):
        for pred in fn.requires:
            require(not pred.guarded and pred.skip_if is None)
            prior = set()

            def access(line, kind, claim, prior=prior):
                require(claim.antt in prior)

            for c in pred.claims:
                proposition = comparison(
                    number(c.left, env, access, predicate=True),
                    c.op,
                    number(c.right, env, access, predicate=True),
                ).antt
                prior.add(proposition)
                yield proposition

    def emit(self, claim, evidence, path=()):
        premises = [*self.pre, *path]
        args = " ".join([self.args, *(f"h{i}" for i in range(len(premises)))])
        ty = " → ".join([*premises, claim])
        name = f"goal{self.first + len(self.lines)}"
        self.lines.append(
            f"-- IR state for {self.fn.name}\n{name} : ({self.args} : ℤ) → {ty}\n{name} {args} = {evidence}"
        )
        return f"({name} {args})"

    def cite(self):
        if self.index >= len(self.goals):
            raise ValueError("missing state IR obligation")
        g = self.goals[self.index]
        name = f"goal{self.start + self.index}"
        self.index += 1
        require(all(i < len(self.symbols) for i in g.symbols))
        actual = " ".join(self.symbols[i] for i in g.symbols)
        return f"{name} {self.args} {actual}" + " (omega linear)" * len(g.facts)

    def split(self, test, path, left, right):
        if self.choose is None:
            self.choose = f"goal{self.first + len(self.lines)}"
            self.elim = f"goal{self.first + len(self.lines) + 1}"
            c = self.choose
            e = self.elim
            self.lines.extend(
                [
                    f"""abbrev {c} : Bool → Type 0 → Type 0 → Type 0
{c} true p q = p
{c} false p q = q""",
                    f"""{e} : (b : Bool) (p q : Type 0) → (b ≡ true → p) → (b ≡ false → q) → {c} b p q
{e} true p q f g = f refl
{e} false p q f g = g refl""",
                ]
            )
        yes = left((*path, f"({test} ≡ true)"))
        no = right((*path, f"({test} ≡ false)"))
        return [
            Proof(
                f"({self.choose} {test} {a.claim} {b.claim})",
                f"({self.elim} {test} {a.claim} {b.claim} (λ b{len(path)}. {a.evidence}) (λ b{len(path)}. {b.evidence}))",
            )
            for a, b in zip(yes, no, strict=True)
        ]

    def run(self) -> list[str]:
        def shapes(i, path):
            env = self.initial.copy()
            for name, kind in self.fn.info.parameters.items():
                if kind != "list[int]" or self.fn.info.list_size is not None:
                    continue
                obj = env[name]
                if isinstance(obj, LocalList) and i < len(obj.items):
                    size = self.columns[name + ".size"].antt
                    substitute(env, obj, LocalList(obj.items[:i]))
                    return self.split(
                        f"(eqb {size} {constant(i).antt})",
                        path,
                        lambda p: self.walk(self.fn.body, env, env.copy(), p),
                        lambda p: shapes(i + 1, p),
                    )
            return self.walk(self.fn.body, env, env.copy(), path)

        for post in shapes(0, ()):
            self.emit(post.claim, post.evidence)
        if self.index != len(self.goals):
            raise ValueError("surplus state IR obligations")
        return self.lines

    def read(self, node, env, path, inline=False, predicate=False):
        def check(line, kind, claim):
            self.emit(claim.antt, "omega linear" if inline else self.cite(), path)

        return number(node, env, check, predicate=predicate)

    def slot(self, obj, index, path, inline):
        require(isinstance(index, int))
        obj.require_known(index, 0)
        n = len(obj.items)
        for a, op, b in ((-n, ast.LtE, index), (index, ast.Lt, n)):
            self.emit(
                comparison(constant(a), op, constant(b)).antt,
                "omega linear" if inline else self.cite(),
                path,
            )
        if not -n <= index < n:
            raise Unreachable

    def value(self, node, env, path, inline):
        if isinstance(node, ir.Allocate):
            return LocalList(
                tuple(self.read(item, env, path, inline) for item in node.items)
            )
        require(not isinstance(node, ir.Mapping))
        if isinstance(node, ir.Index):
            require(node.default is None)
            obj = env[node.owner.name]
            if isinstance(obj, LocalList):
                self.slot(obj, node.index, path, inline)
                return obj.items[node.index]
            require(isinstance(obj, Dictionary) and isinstance(node.index, str))
            return self.read(ir.Item(node.owner, node.index), env, path, inline, True)
        if isinstance(node, ir.Read) and isinstance(
            env[node.name], (LocalList, Dictionary)
        ):
            return env[node.name]
        return self.read(node, env, path, inline)

    def prepare(self, node, env, path, inline):
        entry = self.available.get(node.name)
        require(isinstance(entry, CertifiedState))
        fn = entry.fn
        local = {}
        for (key, kind), arg in zip(fn.info.parameters.items(), node.args, strict=True):
            if kind == "int":
                # Frames distinguish writes by identity. A repeated call can
                # pass the very term already stored in a slot. Give each formal
                # its own identity, as in the callee's original input layout.
                local[key] = replace(self.read(arg, env, path, inline))
                continue
            require(isinstance(arg, ir.Read))
            obj = env[arg.name]
            if isinstance(obj, LocalList):
                require(
                    fn.info.list_size is None
                    or (obj.gap is None and len(obj.items) == fn.info.list_size)
                )
            else:
                require(isinstance(obj, Dictionary))
            local[key] = local["@" + key] = obj
        before = local.copy()
        for pre in self.requires(fn, local):
            self.emit(pre, "omega linear" if inline else self.cite(), path)
        return fn, before, local

    def apply_updates(self, before, local, env, inline):
        for key, obj in before.items():
            if not key.startswith("@"):
                continue
            updated = local[key]
            substitute(env, obj, updated)
            if inline:
                continue
            if isinstance(obj, LocalList):
                # Match apply_frame's fresh binders: changed surviving slots
                # first, then appended values. Removed slots have no post-state.
                kept = min(len(obj.items), len(updated.items))
                self.symbols.extend(
                    b.antt
                    for a, b in zip(obj.items[:kept], updated.items[:kept], strict=True)
                    if a is not b
                )
                self.symbols.extend(t.antt for t in updated.items[kept:])
            else:
                self.symbols.extend(
                    updated.entries[k].value.antt
                    for k in sorted(updated.entries)
                    if obj.entries.get(k) is not updated.entries[k]
                )

    def invoke(self, node, stmt, rest, original, env, path, inline):
        """Run the continuation at each actual return of the called function.

        At the outer call boundary there is one symbolic continuation per
        distinct write set. Multiple concrete exits with the same footprint
        must specialize that same proof using their own values and path.
        Nested calls pass only concrete roots and never add symbolic binders.
        """
        fn, before, local = self.prepare(node, env, path, inline)
        require(inline or all(pred.skip_if is None for pred in fn.ensures))
        size = shape(fn.info, before)
        frames = [f for f in self.available[node.name].frames if f.size == size]
        if not frames:
            # No successful callee return at this input length. Bind the
            # symbolic normal-return obligation to the concrete caller arm.
            impossible = comparison(constant(0), ast.Lt, constant(0)).antt
            self.emit(impossible, "omega linear" if inline else self.cite(), path)
            raise Unreachable
        slot = len(self.symbols)
        cursors = {}

        def resume(state, result, current):
            updated = env.copy()
            previous = None
            if not inline:
                frame = summarize(before, state, node.lineno)
                if size is None and frame.size is not None:
                    # Callee uses a relative suffix, caller knows the entire list.
                    n = frame.size
                    frame = replace(
                        frame,
                        size=None,
                        slots=tuple(
                            i if i < fn.info.prefix else i - n for i in frame.slots
                        ),
                    )
                require(frame in frames)
                if frame in cursors:
                    previous = self.index, self.symbols
                    self.index, snapshot = cursors[frame]
                    self.symbols = snapshot.copy()
                else:
                    require(frames[len(cursors)] == frame)
                    cursors[frame] = (self.index, self.symbols.copy())
                binders = [result.antt]
                if len(frames) > 1:
                    binders.append(constant(frames.index(frame)).antt)
                self.symbols[slot : slot + len(binders)] = binders

            self.apply_updates(before, state, updated, inline)
            if isinstance(stmt, ir.Return):
                proof = (
                    inline(updated, result, current)
                    if inline
                    else self.finish(original, updated, result, current)
                )
            else:
                if isinstance(stmt, ir.Assign):
                    updated[stmt.name] = result
                proof = self.walk(rest, original, updated, current, inline)
            if previous is not None:
                self.index, self.symbols = previous
            return proof

        proof = self.walk(fn.body, before, local, path, resume)
        require(inline or len(cursors) == len(frames))
        return proof

    def walk(self, body, original, env, path, inline=False):
        try:
            return self.execute(body, original, env, path, inline)
        except Unreachable:
            if inline:
                raise OutsideFragment from None
            # A failed bounds check can be admitted only on an impossible arm.
            return [
                Proof("((of_nat 0) < (of_nat 0))", "omega linear")
                for pred in self.fn.ensures
                for _ in pred.claims
            ]

    def native_test(self, test, env, path, inline):
        kind = {
            ast.Eq: "eqb",
            ast.NotEq: "eqb",
            ast.Gt: "ltb",
            ast.Lt: "ltb",
            ast.GtE: "leb",
            ast.LtE: "leb",
        }[test.op]
        a = self.read(test.left, env, path, inline).antt
        b = self.read(test.right, env, path, inline).antt
        if test.op in (ast.Gt, ast.GtE):
            a, b = b, a
        return f"({kind} {a} {b})", test.op is ast.NotEq

    def branch(self, stmt, rest, original, env, path, inline):
        # The symbolic executor visits short-circuit exits in goal order.
        # Build a trie of actual native Boolean tests before eliminating
        # them. Negation and != can both reverse the successor order.
        nodes = {}
        leaves = {}

        def exits(test, prefix):
            # Read a nullable operand only after the earlier conditions on
            # this prefix, even when the current exit is deferred.
            match test:
                case bool(value):
                    yield value, prefix
                case ir.Negate(inner):
                    for value, steps in exits(inner, prefix):
                        yield not value, steps
                case ir.Junction(proceed, parts):
                    pending = [prefix]
                    for part in parts:
                        continuing = []
                        for previous in pending:
                            for value, steps in exits(part, previous):
                                if value == proceed:
                                    continuing.append(steps)
                                else:
                                    yield value, steps
                        pending = continuing
                    for steps in pending:
                        yield proceed, steps
                case ir.Compare():
                    for holds in (True, False):
                        native, negated = self.native_test(
                            test, env, path + prefix, inline
                        )
                        nodes[prefix] = native
                        arm = "true" if holds != negated else "false"
                        yield holds, (*prefix, f"({native} ≡ {arm})")
                case _:
                    raise OutsideFragment

        for truth, prefix in exits(stmt.test, ()):
            require(prefix not in leaves)
            body = (stmt.yes if truth else stmt.no) + rest
            leaves[prefix] = self.walk(
                body, original, env.copy(), path + prefix, inline
            )

        def combine(current):
            prefix = current[len(path) :]
            if prefix in leaves:
                require(prefix not in nodes)
                return leaves[prefix]
            require(prefix in nodes)
            return self.split(nodes[prefix], current, combine, combine)

        return combine(path)

    def indexed_pop(self, stmt, rest, original, env, path, inline):
        """Partition the actual index before changing any alias or target."""
        obj = env[stmt.owner.name]
        require(isinstance(obj, LocalList) and obj.gap is None)
        size = len(obj.items)
        require(size <= 128)
        index = self.read(stmt.index, env, path, inline)
        for bound in (
            comparison(constant(-size), ast.LtE, index),
            comparison(index, ast.Lt, constant(size)),
        ):
            self.emit(bound.antt, "omega linear" if inline else self.cite(), path)
        if not size:
            raise Unreachable

        def partition(lo, hi, current):
            if hi == lo + 1:
                position = lo if lo >= 0 else size + lo
                branch = env.copy()
                remaining = LocalList(obj.items[:position] + obj.items[position + 1 :])
                substitute(branch, obj, remaining)
                if stmt.target is not None:
                    branch[stmt.target] = obj.items[position]
                return self.walk(rest, original, branch, current, inline)
            mid = (lo + hi) // 2
            return self.split(
                f"(ltb {index.antt} {constant(mid).antt})",
                current,
                lambda p: partition(lo, mid, p),
                lambda p: partition(mid, hi, p),
            )

        return partition(-size, size, path)

    def execute(self, body, original, env, path, inline):
        for i, stmt in enumerate(body):
            self.steps += 1
            require(self.steps <= 2048)
            node = stmt.value if isinstance(stmt, (ir.Return, ir.Assign)) else stmt
            if isinstance(node, ir.Call):
                return self.invoke(
                    node, stmt, body[i + 1 :], original, env, path, inline
                )
            match stmt:
                case ir.Branch():
                    return self.branch(stmt, body[i + 1 :], original, env, path, inline)
                case ir.Assign(name, ir.Index(owner, str() as key, _, default)) if (
                    default is not None
                ):
                    obj = env[owner.name]
                    require(isinstance(obj, Dictionary))
                    entry = obj.entry(key)
                    fallback = self.read(default, env, path, inline)
                    test = f"(eqb {entry.present.antt} (of_nat 1))"
                    rest = body[i + 1 :]
                    return self.split(
                        test,
                        path,
                        lambda p, rest=rest, entry=entry: self.walk(
                            rest, original, {**env, name: entry.value}, p, inline
                        ),
                        lambda p, rest=rest, fallback=fallback: self.walk(
                            rest, original, {**env, name: fallback}, p, inline
                        ),
                    )
                case ir.Assign(name, expr):
                    env[name] = self.value(expr, env, path, inline)
                case ir.Pop(owner, target, _, index):
                    if not isinstance(index, int):
                        return self.indexed_pop(
                            stmt, body[i + 1 :], original, env, path, inline
                        )
                    obj = env[owner.name]
                    require(isinstance(obj, LocalList))
                    if index == -1:
                        require(obj.gap is None or len(obj.items) > obj.prefix)
                        claim = comparison(constant(0), ast.Lt, obj.length())
                        self.emit(
                            claim.antt, "omega linear" if inline else self.cite(), path
                        )
                        if not obj.items:
                            raise Unreachable
                    else:
                        require(obj.gap is None)
                        self.slot(obj, index, path, inline)
                    remaining = list(obj.items)
                    popped = remaining.pop(index)
                    substitute(
                        env, obj, LocalList(tuple(remaining), obj.gap, obj.prefix)
                    )
                    if target is not None:
                        env[target] = popped
                case ir.Store(owner, index, value):
                    item = self.read(value, env, path, inline)
                    obj = env[owner.name]
                    if isinstance(obj, LocalList):
                        cells = list(obj.items)
                        if index is None:
                            cells.append(item)
                        else:
                            self.slot(obj, index, path, inline)
                            cells[index] = item
                        substitute(
                            env, obj, LocalList(tuple(cells), obj.gap, obj.prefix)
                        )
                    elif isinstance(obj, Dictionary) and isinstance(index, str):
                        substitute(env, obj, obj.write(index, item))
                    else:
                        raise OutsideFragment
                case ir.Return(expr):
                    value = self.value(expr, env, path, inline)
                    require(isinstance(value, Term))
                    if inline:
                        return inline(env, value, path)
                    return self.finish(original, env, value, path)
                case _:
                    raise OutsideFragment
        raise OutsideFragment

    def finish(self, original, env, result, path):
        frame = summarize(original, env, self.fn.lineno)
        if frame not in self.frames:
            self.frames.append(frame)
        view = {**original, "result": result}
        for key, obj in original.items():
            if key.startswith("@"):
                view[key[1:]] = env[key]
                view["old_" + key[1:]] = obj
        proofs = []
        for pred in self.fn.ensures:
            guard = tuple(
                comparison(
                    self.read(c.left, view, path, predicate=True),
                    c.op,
                    self.read(c.right, view, path, predicate=True),
                ).antt
                for c in pred.when
            )
            if pred.skip_if is not None:
                c = pred.skip_if
                require(c.op in (ast.Eq, ast.NotEq) and not guard)
                guard = (
                    comparison(
                        number(c.left, view),
                        ast.NotEq if c.op is ast.Eq else ast.Eq,
                        number(c.right, view),
                    ).antt,
                )
            for c in pred.claims:
                a = self.read(c.left, view, path + guard, predicate=True)
                b = self.read(c.right, view, path + guard, predicate=True)
                claim = comparison(a, c.op, b).antt
                proof = self.cite()
                for i, premise in reversed(list(enumerate(guard))):
                    claim = f"({premise} → {claim})"
                    proof = f"(λ s{i}. {proof})"
                proofs.append(Proof(claim, proof))
        return proofs


class Unreachable(Exception):
    pass


def certificates(fn, start, goals, split, first, available) -> list[str]:
    require(
        fn.ensures
        and not (
            fn.info.boolean
            or fn.info.validate_call
            or fn.info.annotated
            or fn.info.validations
        )
    )
    require(all(not p.guarded for p in fn.ensures))
    replay = Replay(fn, start, goals, first, available)
    lines = replay.run()
    available[fn.name] = CertifiedState(fn, tuple(replay.frames))
    return lines
