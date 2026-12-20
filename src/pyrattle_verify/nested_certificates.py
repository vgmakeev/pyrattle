"""Nested induction over scalar while loops.

A loop receives a continuation for its final register values. The inner
induction establishes the outer step for any exit satisfying the inner
invariant and the negated guard. Each level has a separate natural budget.
"""

import ast
from collections.abc import Callable
from dataclasses import dataclass

from . import python_ir as ir
from .certificates import (
    Certified,
    Leaf,
    OutsideFragment,
    Tree,
    assertion,
    integer,
    operands,
)
from .control_certificates import decision_tree, paths
from .loop_certificates import assignments, writes
from .stack_translation import equalities


def bind(names, body):
    for name in reversed(names):
        body = f"(λ {name}. {body})"
    return body


def arrows(assumptions):
    return "".join(f"{claim} → " for claim in assumptions)


@dataclass
class Induction:
    run: str
    theorem: str
    registers: list[str]
    exit_facts: list[str]
    exit_claims: list[str]
    start: str
    evidence: str


class Encoder:
    def __init__(self, fn, start, goals, split, first):
        self.source_step = fn.source_step
        self.args = {name: f"x{i}" for i, name in enumerate(fn.info.parameters)}
        self.posts = [
            f"ensures at line {pred.lineno}" for pred in fn.ensures for _ in pred.claims
        ]
        self.start = start
        self.goals = goals
        self.split = split
        self.first = first
        self.index = 0
        self.branches = 0
        self.symbols = []
        self.lines: list[str] = []
        self.bound = self.declare("""{name} : (n : ℕ) (r t : ℤ) → (of_nat 0) ≤ r → r ≤ of_nat (suc n) → t < r → of_nat (suc n) ≡ of_nat n + (of_nat 1) → t ≤ of_nat n
{name} n r t h a b e = omega linear""")
        self.init = self.declare("""{name} : (x : ℤ) → of_nat (up x) ≡ x → x ≤ of_nat (up x)
{name} x h = omega linear""")

    def declare(self, text):
        name = f"goal{self.first + len(self.lines)}"
        self.lines.append(text.replace("{name}", name))
        return name

    def cite(self, kind):
        if self.index >= len(self.goals) or self.goals[self.index].kind != kind:
            raise ValueError("nested loop obligations disagree with IR")
        goal = self.goals[self.index]
        name = f"goal{self.start + self.index}"
        self.index += 1
        if any(i >= len(self.symbols) for i in goal.symbols):
            raise ValueError("loop obligation uses a future register")
        terms = [*self.args.values(), *(self.symbols[i] for i in goal.symbols)]
        return f"({name} {' '.join(terms)}" + " (omega linear)" * len(goal.facts) + ")"

    @staticmethod
    def guard(condition, env):
        a, op, b = operands(condition, env)
        kind, opposite = {
            ast.Lt: ("ltb", f"({b} ≤ {a})"),
            ast.LtE: ("leb", f"({b} < {a})"),
            ast.Eq: ("eqb", f"({a} ≢ {b})"),
            ast.NotEq: ("eqb", f"({a} ≡ {b})"),
        }[op]
        test = f"({kind} {a} {b})"
        return test, op, opposite

    def join(self, tree: Tree, motives) -> Leaf:
        if isinstance(tree, Leaf):
            return tree
        yes = self.join(tree.yes, motives)
        no = self.join(tree.no, motives)
        self.branches += 1
        witness = f"b{self.branches}"
        return Leaf(
            f"(cond {tree.test} {yes.value} {no.value})",
            tuple(
                f"({self.split} {tree.test} {yes.value} {no.value} {motive} (λ {witness}. {a}) (λ {witness}. {b}))"
                for motive, a, b in zip(motives, yes.proofs, no.proofs, strict=True)
            ),
        )

    def block(
        self,
        body,
        env,
        context,
        facts,
        motives,
        back_edge: Callable[[dict[str, str]], Leaf] | None = None,
    ) -> Leaf:
        """Thread each exit through the remaining instructions, in path-goal order."""
        for i, stmt in enumerate(body):
            rest = body[i + 1 :]
            if isinstance(stmt, ir.Assert):
                # Bind a proved fact before using it to justify the tail.
                # The theorem must establish the original IR comparison.
                claims = [assertion(c, env) for c in stmt.claims]
                premises = [
                    (f"checked{self.index}", claim, self.cite(stmt.kind))
                    for claim in claims
                ]
                tail = self.block(
                    rest, env, context, facts + claims, motives, back_edge
                )
                proofs = tail.proofs
                for name, claim, proof in reversed(premises):
                    proofs = tuple(
                        f"((λ ({name} : {claim}). {value}) {proof})" for value in proofs
                    )
                return Leaf(tail.value, proofs)
            if isinstance(stmt, ir.Branch):
                rows = []
                for truth, path in paths(stmt.test):
                    known = facts + [
                        assertion(c, env) if positive else self.guard(c, env)[2]
                        for c, positive in path
                    ]
                    child = self.block(
                        (stmt.yes if truth else stmt.no) + rest,
                        env,
                        context,
                        known,
                        motives,
                        back_edge,
                    )
                    rows.append((path, child))
                return self.join(decision_tree(rows, env), motives)
            if isinstance(stmt, ir.Loop):
                inner = self.loop(stmt, env, context, facts)
                resumed = env | dict(zip(stmt.writes, inner.registers, strict=True))
                tail = self.block(
                    rest,
                    resumed,
                    [*context, *inner.registers],
                    [*facts, *inner.exit_claims],
                    motives,
                    back_edge,
                )
                cont = bind(inner.registers, tail.value)
                binders = [*inner.registers, *inner.exit_facts]
                return Leaf(
                    f"({inner.run} {inner.start} {cont})",
                    tuple(
                        f"({inner.theorem} {inner.start} {cont} {motive} {inner.evidence} {bind(binders, proof)})"
                        for motive, proof in zip(motives, tail.proofs, strict=True)
                    ),
                )
            if isinstance(stmt, ir.Return) and back_edge is None:
                return Leaf(
                    integer(stmt.value, env),
                    tuple(self.cite(kind) for kind in self.posts),
                )
            env = assignments((stmt,), env)
        if back_edge is None:
            raise OutsideFragment("missing scalar return after loop")
        return back_edge(env)

    def loop(self, stmt, entry, context, inherited):
        names = stmt.writes
        if tuple(sorted(set(writes(stmt.body)))) != names:
            raise ValueError("nested loop register layout differs from its assignments")
        if not names or self.args.keys() & set(names):
            raise OutsideFragment("nested loops require initialized local registers")
        regs = [f"v{i + len(self.symbols)}" for i in range(len(names))]
        self.symbols.extend(regs)
        head = entry | dict(zip(names, regs, strict=True))
        inv = [assertion(c, head) for c in stmt.invariant]
        rank = integer(stmt.measure, head)
        nonnegative = f"((of_nat 0) ≤ {rank})"
        if nonnegative not in inv:
            raise OutsideFragment("each loop needs an explicit nonnegative measure")
        initial = integer(stmt.measure, entry)
        entries = [self.cite("invariant entry") for _ in inv]
        positive = self.cite("measure nonnegative")
        initial_bound = (
            f"({self.init} {initial} (of_nat-up {entries[inv.index(nonnegative)]}))"
        )
        test, op, opposite = self.guard(stmt.test, head)
        assumptions = [*inherited, *inv]
        proofs = [f"h{i}" for i in range(len(assumptions))]
        fixed = " ".join(proofs[: len(inherited)])

        def back_edge(after):
            preserved = [self.cite("invariant preservation") for _ in inv]
            decrease = self.cite("strict decrease")
            bound = f"({self.bound} n {rank} {integer(stmt.measure, after)} {positive} lim {decrease} (of_nat-suc n))"
            updated = " ".join([*context, *(after[k] for k in names)])
            step_proof = (
                equalities(self.source_step, head, after) if self.source_step else ""
            )
            return Leaf(
                f"({{run}} n {updated} k)",
                (
                    f"{step_proof}({{theorem}} n {updated} k p {fixed} {' '.join(preserved)} {bound} finish)",
                ),
            )

        # Declare child inductions first. Only then do we know the numbers
        # of the two mutually corresponding recursive references at this level.
        step = self.block(
            stmt.body,
            head,
            [*context, *regs],
            [*assumptions, assertion(stmt.test, head)],
            ["p"],
            back_edge,
        )
        run = f"goal{self.first + len(self.lines)}"
        theorem = f"goal{self.first + len(self.lines) + 1}"
        advance = step.value.format(run=run)
        transition = step.proofs[0].format(run=run, theorem=theorem)
        inputs = " ".join([*context, *regs])
        cont = "ℤ → " * len(regs) + "ℤ"
        output = f"(k {' '.join(regs)})"
        yes, no = (output, advance) if op is ast.NotEq else (advance, output)
        self.declare(f"""-- Nested while at line {stmt.lineno}
{run} : ℕ → ({inputs} : ℤ) → ({cont}) → ℤ
{run} zero {inputs} k = {output}
{run} (suc n) {inputs} k = cond {test} {yes} {no}""")
        stop = f"(finish {' '.join([*regs, *proofs[len(inherited) :]])} (omega linear))"
        yes_proof, no_proof = (
            (stop, transition) if op is ast.NotEq else (transition, stop)
        )
        final = f"(({' '.join(regs)} : ℤ) → {arrows(inv)}{opposite} → p {output})"
        parameters = f"{inputs} k p {' '.join(proofs)} lim finish"
        self.declare(f"""{theorem} : (n : ℕ) ({inputs} : ℤ) (k : {cont}) (p : ℤ → Type 0) → {arrows(assumptions)}{rank} ≤ of_nat n → {final} → p ({run} n {inputs} k)
unfolding {run}
{theorem} zero {parameters} = {stop}
{theorem} (suc n) {parameters} = {self.split} {test} {yes} {no} p (λ yes. {yes_proof}) (λ no. {no_proof})""")
        initial_values = " ".join([*context, *(entry[k] for k in names)])
        initial_evidence = " ".join(
            ["(omega linear)"] * len(inherited) + entries + [initial_bound]
        )
        return Induction(
            run,
            theorem,
            regs,
            [f"e{regs[0]}a{i}" for i in range(len(inv) + 1)],
            [*inv, opposite],
            f"(up {initial}) {initial_values}",
            initial_evidence,
        )


def certificates(fn, start, goals, split, first, available) -> list[str]:
    encoder = Encoder(fn, start, goals, split, first)
    args = encoder.args
    pre = [assertion(c, args) for p in fn.requires for c in p.claims]
    posts = [c for p in fn.ensures for c in p.claims]
    if not posts:
        raise OutsideFragment
    motives = [bind(["res"], assertion(c, args | {"result": "res"})) for c in posts]
    tree = encoder.block(fn.body, args, list(args.values()), pre, motives)
    value = tree.value
    offset = first + len(encoder.lines)
    binders = " ".join([*args.values(), *(f"p{i}" for i in range(len(pre)))])
    for c, proof in zip(posts, tree.proofs, strict=True):
        statement = assertion(c, args | {"result": value})
        encoder.declare(f"""-- IR contract for {fn.name}
{{name}} : ({" ".join(args.values())} : ℤ) → {arrows(pre)}{statement}
{{name}} {binders} = {proof}""")
    if encoder.index != len(goals):
        raise ValueError("surplus nested loop obligations")
    available[fn.name] = Certified(fn, value, offset)
    return encoder.lines
