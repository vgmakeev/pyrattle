"""Compose path proofs into theorems about a pure, integer Python IR subset.

The statement encoder reads the instructions and predicates directly. It
never reads symbolic environments, path conditions, claims or branch rules.
A proof leaf cites the corresponding path theorem by number. AnTT must check
the conclusion and derive every branch premise from the actual Boolean tests.
"""

import ast
import re
from collections.abc import Mapping
from dataclasses import dataclass

from . import python_ir as ir
from .primitives import SCALARS, render
from .source_expression import TranslationError

_IMPORTS = """from Prim.Native.Nat use ℕ, zero, suc
from native.Int use mul_nonneg, up, of_nat-up, of_nat-suc, ltb, leb, eqb
from std.Path use refl, sym
from std.Bool use Bool, cond, true, false, ◌||◌, false≢true
from std.List use any
from std.Logic use ◌⊎◌, inl, inr"""

_SPLIT = """{split} : (b : Bool) (x y : ℤ) (p : ℤ → Type 0) → (b ≡ true → p x) → (b ≡ false → p y) → p (cond b x y)
{split} true x y p f g = f refl
{split} false x y p f g = g refl"""


_BIND = """-- Integer call composition: any result satisfying the callee contract suffices
{rule} : (v : ℤ) (contract : ℤ → Type 0) (k : ℤ → ℤ) (post : ℤ → Type 0) →
  contract v → ((w : ℤ) → contract w → post (k w)) → post (k v)
{rule} v contract k post callee continuation = continuation v callee"""

_CHECK = """{rule} : (p : Type 0) → p → (q : Type 0) → q → q
{rule} p h q k = k"""


def conjunction(parts):
    """AnTT products are flat. Preserve the source clause order."""
    return "(" + " × ".join(parts) + ")"


def pair(proofs):
    return "(" + ", ".join(proofs) + ")" if len(proofs) > 1 else proofs[0]


def projections(n):
    return [f"evidence.{i}" for i in range(n)] if n > 1 else ["evidence"]


class OutsideFragment(Exception):
    """The original obligation checker still handles these functions."""


@dataclass(frozen=True)
class Leaf:
    value: str
    proofs: tuple[str, ...]


@dataclass(frozen=True)
class Fork:
    test: str
    yes: "Tree"
    no: "Tree"

    @property
    def value(self) -> str:
        return f"(cond {self.test} {self.yes.value} {self.no.value})"


type Tree = Leaf | Fork


@dataclass(frozen=True)
class ListTerm:
    """An arbitrary-length list at the current heap version."""

    value: str


def integer(expr: ir.Scalar, env: Mapping[str, object]) -> str:
    match expr:
        case int(n):
            return f"(of_nat {n})" if n >= 0 else f"((of_nat 0) - (of_nat {-n}))"
        case ir.Read(name):
            if name not in env:
                raise ValueError(f"unbound IR variable {name}")
            value = env[name]
            if not isinstance(value, str):
                raise OutsideFragment
            return value
        case ir.Sum(owner):
            cells = env.get(owner.name)
            total = env.get("$sum")
            if not isinstance(cells, ListTerm) or not isinstance(total, str):
                raise OutsideFragment
            return f"({total} {cells.value})"
        case ir.Length(owner):
            cells = env[owner.name]
            if isinstance(cells, ListTerm):
                return f"(of_nat (length {cells.value}))"
            if not isinstance(cells, list):
                raise OutsideFragment
            return integer(len(cells), env)
        case ir.Arithmetic(a, op, b):
            if op in SCALARS.values():
                special = render(op, integer(a, env), integer(b, env))
                if special is None or len(special) > 65536:
                    raise OutsideFragment
                return special
            symbol = {
                ast.Add: "+",
                ast.Sub: "-",
                ast.Mult: "*",
                ast.FloorDiv: "/",
                ast.Mod: "%",
            }.get(op)
            if symbol is None:
                raise OutsideFragment
            result = f"({integer(a, env)} {symbol} {integer(b, env)})"
            if len(result) > 65536:
                raise ValueError("IR arithmetic expansion too large")
            return result
        case _:
            raise OutsideFragment


def operands(c: ir.Compare, env: Mapping[str, object]):
    a, b = integer(c.left, env), integer(c.right, env)
    if c.op is ast.Gt:
        return b, ast.Lt, a
    if c.op is ast.GtE:
        return b, ast.LtE, a
    return a, c.op, b


def assertion(c: ir.Compare, env: Mapping[str, object]) -> str:
    a, op, b = operands(c, env)
    symbol = {ast.Eq: "≡", ast.NotEq: "≢", ast.Lt: "<", ast.LtE: "≤"}[op]
    return f"({a} {symbol} {b})"


@dataclass(frozen=True)
class Certified:
    definition: ir.Definition
    value: str
    first: int
    translation: bool = False


def scalar_suffix(body, env, name):
    """Build a function of the last call's result for a straight-line suffix."""
    if not body or not isinstance(body[-1], ir.Return):
        return None
    *updates, tail = body
    if any(isinstance(item, list) for item in env.values()):
        return None
    if not all(isinstance(stmt, ir.Assign) for stmt in updates):
        return None
    if not all(isinstance(stmt.value, (int, ir.Read, ir.Arithmetic)) for stmt in body):
        return None

    def continuation(value):
        scope = {**env, name: value}
        for stmt in updates:
            scope[stmt.name] = integer(stmt.value, scope)
        return integer(tail.value, scope)

    return continuation


class Encoder:
    """Replay calls in source order, citing only previously certified functions."""

    def __init__(self, start, goals, inputs, available, posts, first):
        self.start = start
        self.goals = goals
        self.inputs = list(inputs.values())
        self.env = inputs
        self.available = available
        self.posts = posts
        self.guards: list[tuple[ir.Compare, ...]] = [() for _ in posts]
        self.first = first
        self.helpers: dict[str, str] = {}

        self.position = 0
        self.fresh = 0
        self.call_guards: dict[int, dict[int, tuple[int, ...]]] = {}

    def helper(self, rule):
        return self.helpers.setdefault(rule, f"goal{self.first + len(self.helpers)}")

    def cite(self, results, facts):
        i = self.position
        if i >= len(self.goals):
            raise ValueError("IR paths exceed generated obligations")
        self.position += 1
        # Symbol indices select actual call results for the theorem's binders.
        # Its hypotheses and conclusion must still typecheck independently.
        args = [*self.inputs, *(results[j] for j in self.goals[i].symbols), *facts]
        proof = f"goal{self.start + i} " + " ".join(args)
        if len(proof) > 131072:
            raise OutsideFragment
        return proof

    def call(self, node, env, results, facts, contract=None):
        target = self.available.get(node.name)
        if not isinstance(target, Certified) or any(arg is None for arg in node.args):
            raise OutsideFragment
        args = [integer(arg, env) for arg in node.args]
        pre = [
            f"({self.cite(results, facts)})"
            for p in target.definition.requires
            for _ in p.claims
        ]
        guards = self.call_guards.get(self.fresh, {})
        entry = facts.copy()
        theorem = target.first
        for index, p in enumerate(target.definition.ensures):
            witnesses = guards.get(index, ())
            if len(witnesses) == len(p.when):
                if any(i < 0 or i >= len(entry) for i in witnesses):
                    raise OutsideFragment("missing call guard")
                if contract is not None:
                    names = dict(
                        zip(target.definition.info.parameters, args, strict=True)
                    )
                    names["result"] = "w"
                    contract.extend(assertion(c, names) for c in p.claims)
                applied = " ".join([*args, *pre, *(entry[i] for i in witnesses)])
                facts.extend(
                    f"(goal{theorem + j} {applied})" for j in range(len(p.claims))
                )
            theorem += len(p.claims)
        # Simultaneous substitution, including permutations and repeated arguments.
        size = 0

        def substitute(match):
            nonlocal size
            value = args[int(match[1])]
            size += len(value)
            if size > 65536:
                raise OutsideFragment
            return value

        value = re.sub(r"\bx([0-9]+)\b", substitute, target.value)
        results[self.fresh] = value
        self.fresh += 1
        return value

    def slot(self, items, index, results, facts, checks):
        if (
            not isinstance(items, list)
            or type(index) is not int
            or not -len(items) <= index < len(items)
        ):
            raise OutsideFragment
        for claim in (
            ir.Compare(-len(items), ast.LtE, index),
            ir.Compare(index, ast.Lt, len(items)),
        ):
            checks.append((assertion(claim, {}), self.cite(results, facts)))
        return items[index]

    def leaf(self, result, results, facts, checks, *, unreachable=False) -> Leaf:
        proofs = []
        for post, guards in zip(self.posts, self.guards, strict=True):
            proof = (
                "omega linear"
                if unreachable
                else self.cite(results, [*facts, *guard_names(guards)])
            )
            if checks:
                guard = self.helper(_CHECK)
                conclusion = assertion(post, dict(self.env, result=result))
                for claim, evidence in checks:
                    proof = f"{guard} {claim} ({evidence}) {conclusion} ({proof})"
                    if len(proof) > 131072:
                        raise OutsideFragment
            proofs.append(proof)
        return Leaf(result, tuple(proofs))

    def bind(self, call, env, results, facts, checks, continuation) -> Leaf:
        """Prove the caller's suffix under an abstract integer w and its contract."""
        contract = []
        prior = len(facts)
        index = self.fresh
        actual = self.call(call, env, results, facts, contract)
        result = continuation(actual)
        if not contract:
            return self.leaf(result, results, facts, checks)
        symbolic = self.leaf(
            continuation("w"),
            {**results, index: "w"},
            [*facts[:prior], *projections(len(contract))],
            checks,
        )
        rule = self.helper(_BIND)
        signature = conjunction(contract)
        evidence = pair(facts[prior:])
        proofs = []
        for post, body in zip(self.posts, symbolic.proofs, strict=True):
            motive = assertion(post, dict(self.env, result="output"))
            proof = (
                f"{rule} {actual} (λ w. {signature}) (λ w. {symbolic.value}) "
                f"(λ output. {motive}) {evidence} (λ w evidence. {body})"
            )
            if len(proof) > 131072:
                raise OutsideFragment
            proofs.append(proof)
        return Leaf(result, tuple(proofs))

    def encode(self, body, env, results, facts, checks) -> Tree:
        from .control_certificates import expand

        for i, step in enumerate(body):
            expanded = expand(self, step, body[i + 1 :], env, results, facts, checks)
            if expanded is not None:
                return expanded
            match step:
                case ir.Assign(name, ir.Allocate(items)):
                    env[name] = [integer(item, env) for item in items]
                case ir.Assign(name, ir.Read(source)) if isinstance(
                    env.get(source), list
                ):
                    env[name] = env[source]
                case ir.Assign(name, ir.Index(owner, index, default=None)):
                    env[name] = self.slot(
                        env[owner.name], index, results, facts, checks
                    )
                case ir.Pop(owner, target, _, int() as index):
                    previous = env[owner.name]
                    if not isinstance(previous, list):
                        raise OutsideFragment
                    length = len(previous)
                    bounds = (
                        [ir.Compare(0, ast.Lt, length)]
                        if index == -1
                        else [
                            ir.Compare(-length, ast.LtE, index),
                            ir.Compare(index, ast.Lt, length),
                        ]
                    )
                    for bound in bounds:
                        checks.append((assertion(bound, {}), self.cite(results, facts)))
                    if not -length <= index < length:
                        return self.leaf(
                            integer(0, {}), results, facts, checks, unreachable=True
                        )
                    updated = previous.copy()
                    popped = updated.pop(index)
                    env = {k: updated if v is previous else v for k, v in env.items()}
                    if target is not None:
                        env[target] = popped
                case ir.Store(owner, index, value):
                    previous = env[owner.name]
                    if not isinstance(previous, list):
                        raise OutsideFragment
                    updated = previous.copy()
                    if index is None:
                        updated.append(integer(value, env))
                    else:
                        self.slot(previous, index, results, facts, checks)
                        updated[index] = integer(value, env)
                    # Alias identity is shared only in this arm. Never mutate
                    # a list referenced by the sibling arm's environment.
                    env = {k: updated if v is previous else v for k, v in env.items()}
                case ir.Assert(claims):
                    proofs = [
                        (assertion(c, env), self.cite(results, facts)) for c in claims
                    ]
                    checks.extend(proofs)
                    facts.extend(f"({proof})" for _, proof in proofs)
                case ir.Assign(
                    name, (int() | ir.Read() | ir.Arithmetic() | ir.Length()) as value
                ):
                    env[name] = integer(value, env)
                case ir.Assign(name, ir.Call() as call):
                    continuation = scalar_suffix(body[i + 1 :], env, name)
                    if continuation is not None:
                        return self.bind(
                            call, env, results, facts, checks, continuation
                        )
                    env[name] = self.call(call, env, results, facts)
                case ir.Call():
                    self.call(step, env, results, facts)
                case ir.Return(ir.Index(owner, index, default=None)):
                    result = self.slot(env[owner.name], index, results, facts, checks)
                    return self.leaf(result, results, facts, checks)
                case ir.Return(ir.Call() as call):
                    return self.bind(call, env, results, facts, checks, lambda w: w)
                case ir.Return(value):
                    return self.leaf(integer(value, env), results, facts, checks)
                case ir.Branch(ir.Compare() as test, yes, no):
                    a, op, b = operands(test, env)
                    kind = {
                        ast.Eq: "eqb",
                        ast.NotEq: "eqb",
                        ast.Lt: "ltb",
                        ast.LtE: "leb",
                    }[op]
                    rest = body[i + 1 :]
                    left = self.encode(
                        yes + rest,
                        env.copy(),
                        results.copy(),
                        [*facts, "(omega linear)"],
                        checks.copy(),
                    )
                    right = self.encode(
                        no + rest,
                        env.copy(),
                        results.copy(),
                        [*facts, "(omega linear)"],
                        checks.copy(),
                    )
                    if op is ast.NotEq:
                        left, right = right, left
                    return Fork(f"({kind} {a} {b})", left, right)
                case _:
                    raise OutsideFragment
        raise ValueError("IR path ends without a return")


def has_loop(body: ir.Block) -> bool:
    return any(
        isinstance(stmt, ir.Loop)
        or (isinstance(stmt, ir.Branch) and (has_loop(stmt.yes) or has_loop(stmt.no)))
        for stmt in body
    )


def guard_names(guards):
    return [f"condition{i}" for i in range(len(guards))]


def certificates(
    fn: ir.Definition, start: int, goals, split: str, first: int, available, call_guards
) -> list[str]:
    from . import length_loops

    if fn.source_step is not None and not length_loops.resizes(fn.body):
        raise TranslationError(f"{fn.name}: lost source stack step")
    if length_loops.resizes(fn.body):
        return length_loops.certificates(fn, start, goals, split, first)
    info = fn.info
    if (
        info.records
        or info.validate_call
        or info.validations
        or info.annotated
        or (info.boolean and all(kind == "int" for kind in info.parameters.values()))
    ):
        from .validation_certificates import certificates as validate

        return validate(fn, start, goals, split, first, available)
    if has_loop(fn.body) and (
        "list[int]" in info.parameters.values()
        or any(
            isinstance(stmt, ir.Assign) and isinstance(stmt.value, ir.Allocate)
            for stmt in fn.body
        )
    ):
        from .loop_cells import certificates as cell_loop

        return cell_loop(fn, start, goals, split, first)
    if any(
        k.startswith(("list[", "dict[")) or k == "int | None"
        for k in info.parameters.values()
    ):
        from .state_certificates import certificates as state

        return state(fn, start, goals, split, first, available)
    if (
        info.boolean
        or info.validate_call
        or info.validations
        or any(k != "int" for k in info.parameters.values())
    ):
        raise OutsideFragment
    if any(p.guarded or p.skip_if is not None for p in (*fn.requires, *fn.ensures)):
        raise OutsideFragment
    if has_loop(fn.body):
        if any(p.when for p in fn.ensures):
            raise OutsideFragment("conditional guarantees on inductive loops")
        match fn.body:
            case (*prefix, ir.Loop() as stmt, ir.Return()) if all(
                isinstance(s, ir.Assign) for s in prefix
            ) and not has_loop(stmt.body):
                from .loop_certificates import certificates as loop
            case _:
                from .nested_certificates import certificates as loop
        return loop(fn, start, goals, split, first, available)
    env = {name: f"x{i}" for i, name in enumerate(info.parameters)}
    pre = [assertion(c, env) for p in fn.requires for c in p.claims]
    posts = [c for p in fn.ensures for c in p.claims]
    if not posts:
        raise OutsideFragment
    encoder = Encoder(start, goals, env, available, posts, first)
    encoder.call_guards = call_guards
    encoder.guards = [p.when for p in fn.ensures for _ in p.claims]
    tree = encoder.encode(
        fn.body, env.copy(), {}, [f"p{i}" for i in range(len(pre))], []
    )
    if encoder.position != len(goals):
        raise ValueError(f"{fn.name}: IR paths do not match generated obligations")
    args = " ".join(env.values())
    inputs = " ".join([args, *(f"p{i}" for i in range(len(pre)))])
    premises = "".join(f"{p} → " for p in pre)
    result = [template.format(rule=name) for template, name in encoder.helpers.items()]
    first += len(result)
    source = fn.source_expression
    if source is not None and source.parameters != tuple(info.parameters):
        raise TranslationError(f"{fn.name}: source and IR parameter order differs")
    for j, post in enumerate(posts):
        guards = encoder.guards[j]
        conditions = "".join(f"{assertion(c, env)} → " for c in guards)
        params = " ".join([inputs, *guard_names(guards)])
        conclusion = assertion(post, dict(env, result=tree.value))
        motive = assertion(post, dict(env, result="r"))
        proof = compose(tree, split, motive, j, 0)
        if j == 0 and source is not None:
            # Both sides quantify over the same integers. The local proof
            # uses only reflexivity, independently of postconditions or facts.
            proof = f"let translation : {source.value} ≡ {tree.value} = refl in\n    {proof}"
        name = f"goal{first + j}"
        result.append(
            f"-- IR contract for {fn.name}\n{name} : ({args} : ℤ) → {premises}{conditions}{conclusion}\n{name} {params} = {proof}"
        )
    available[fn.name] = Certified(
        fn, tree.value, first, translation=source is not None
    )
    return result


def compose(
    tree: Tree,
    split: str,
    motive: str,
    post: int,
    depth: int,
) -> str:
    if isinstance(tree, Leaf):
        # AnTT checks these arguments against the types of the existing goals.
        return tree.proofs[post]
    yes = compose(tree.yes, split, motive, post, depth + 1)
    no = compose(tree.no, split, motive, post, depth + 1)
    return (
        f"{split} {tree.test} {tree.yes.value} {tree.no.value} (λ r. {motive}) "
        f"(λ b{depth}. {yes}) (λ b{depth}. {no})"
    )


def attach(source: str, functions, count: int):
    split = f"goal{count}"
    declarations = []
    checked = []
    skipped: dict[str, str] = {}
    available = {}
    start = 0
    for fn in functions:
        if fn.node.direct_wp:
            if fn.goals:
                raise ValueError("unexpected path goals for a WP-only function")
            continue
        try:
            proofs = certificates(
                fn.node,
                start,
                fn.goals,
                split,
                count + 1 + len(declarations),
                available,
                fn.call_guards,
            )
        except OutsideFragment as exc:
            missing = sorted(fn.node.callees & skipped.keys())
            if missing:
                reason = "Uncertified dependencies: " + ", ".join(missing)
            elif any(isinstance(step, ir.Loop) for step in fn.node.body):
                reason = "Expected a terminal counter loop with a positive guard and a nonnegative decreasing measure"
            elif fn.info.validate_call or fn.info.validations or fn.info.annotated:
                reason = "Unsupported validated input, decision or boundary handoff"
            elif any(kind != "int" for kind in fn.info.parameters.values()):
                reason = "Unsupported input shape or state transition"
            else:
                reason = "Unsupported instruction, contract or expression size"
            skipped[fn.node.name] = str(exc) or reason
        else:
            checked.append(fn.node.name)
            declarations.extend(proofs)
        if fn.node.source_expression is not None:
            certificate = available.get(fn.node.name)
            if not isinstance(certificate, Certified) or not certificate.translation:
                raise TranslationError(f"{fn.node.name}: missing AST to IR equality")
        start += len(fn.goals)
    if start != count:
        raise ValueError("IR obligation count mismatch")
    from . import scalar_wp

    wp_checked, imports = scalar_wp.append(declarations, functions, count + 1, checked)
    for fn in functions:
        if fn.node.direct_wp:
            if fn.node.name not in wp_checked:
                raise ValueError(
                    f"{fn.node.name}: unsupported instruction in WP program"
                )
            checked.append(fn.node.name)
    if declarations:
        source = (
            imports
            + _IMPORTS
            + "\n"
            + source
            + "\n"
            + _SPLIT.format(split=split)
            + "\n\n"
            + "\n\n".join(declarations)
            + "\n"
        )
        count += 1 + len(declarations)
    return source, count, checked, skipped, wp_checked
