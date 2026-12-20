"""Induction for a terminal while loop over scalar registers.

The natural recursion budget is the initial nonnegative Python measure.
The inductive theorem maintains measure <= remaining budget, so exhausting
the budget requires a separate proof that the actual loop test is false.
"""

import ast

from . import python_ir as ir
from .certificates import (
    Certified,
    Leaf,
    OutsideFragment,
    Tree,
    assertion,
    compose,
    integer,
    operands,
)
from .control_certificates import decision_tree, paths


def assignments(block, env):
    after = env.copy()
    for step in block:
        if not isinstance(step, ir.Assign) or not isinstance(
            step.value, (ir.Read, ir.Arithmetic, int)
        ):
            raise OutsideFragment
        after[step.name] = integer(step.value, after)
    return after


def transitions(body, env, leaf, depth=0) -> Tree:
    """Walk each reachable back edge in execution order, copying state at forks."""
    for i, stmt in enumerate(body):
        if isinstance(stmt, ir.Branch):
            rows = []
            for truth, path in paths(stmt.test):
                rest = (stmt.yes if truth else stmt.no) + body[i + 1 :]
                rows.append((path, transitions(rest, env, leaf, depth + len(path))))
            return decision_tree(rows, env)
        env = assignments((stmt,), env)
    node = leaf(env, depth)
    if not isinstance(node, Leaf):
        raise OutsideFragment
    return node


def writes(body):
    for stmt in body:
        match stmt:
            case ir.Assign(name):
                yield name
            case ir.Branch(_, yes, no):
                yield from writes(yes)
                yield from writes(no)
            case ir.Assert():
                continue
            case ir.Loop(body=nested):
                yield from writes(nested)
            case _:
                raise OutsideFragment


def certificates(fn, start, goals, split, first, available) -> list[str]:
    match fn.body:
        case (
            *prefix,
            ir.Loop() as loop,
            ir.Return((ir.Read() | ir.Arithmetic() | int()) as result),
        ):
            pass
        case _:
            raise OutsideFragment
    inputs = {name: f"x{i}" for i, name in enumerate(fn.info.parameters)}
    entry = assignments(prefix, inputs)
    # Register names follow the fresh-symbol order of the loop head. Rebuild
    # each update from instructions, including reads of earlier assignments.
    names = loop.writes
    if not names or set(names) != set(writes(loop.body)) or set(names) & inputs.keys():
        raise OutsideFragment
    head = entry | {name: f"v{i}" for i, name in enumerate(names)}
    rank = integer(loop.measure, head)
    initial_rank = integer(loop.measure, entry)
    left, op, right = operands(loop.test, head)
    if op not in (ast.Lt, ast.LtE, ast.Eq, ast.NotEq):
        raise OutsideFragment
    inv = [assertion(c, head) for c in loop.invariant]
    nonnegative = f"((of_nat 0) ≤ {rank})"
    if nonnegative not in inv:
        raise OutsideFragment
    pre = [assertion(c, inputs) for p in fn.requires for c in p.claims]
    posts = [c for p in fn.ensures for c in p.claims]
    if not posts:
        raise OutsideFragment
    args = " ".join(inputs.values())
    regs = " ".join(head[k] for k in names)
    initial = " ".join(entry[k] for k in names)
    before = " ".join(f"p{i}" for i in range(len(pre)))
    known = " ".join(f"h{i}" for i in range(len(inv)))
    premises = "".join(f"{p} → " for p in pre)
    assumptions = premises + "".join(f"{p} → " for p in inv)
    returned = integer(result, head)
    run, bound, init = (f"goal{first + i}" for i in range(3))
    op_name = {ast.Lt: "ltb", ast.LtE: "leb", ast.Eq: "eqb", ast.NotEq: "eqb"}[op]
    test = f"({op_name} {left} {right})"
    entries = [f"(goal{start + i} {args} {before})" for i in range(len(inv))]
    base = start + len(inv)
    facts = f"{args} {regs} {before} {known}"

    def cite(index, depth=0):
        # Path lemmas quantify only the registers used by their statement.
        # Induction still passes the complete state to the recursive call.
        if not 0 <= index - start < len(goals):
            raise ValueError("loop goals disagree with IR")
        used = " ".join(head[names[i]] for i in goals[index - start].symbols)
        return f"goal{index} {args} {used} {before} {known}" + " (omega linear)" * (
            1 + depth
        )

    cursor = base + 1

    def back_edge(after, depth) -> Leaf:
        nonlocal cursor
        updated = " ".join(after[k] for k in names)
        next_rank = integer(loop.measure, after)
        preserved = " ".join(f"({cite(cursor + i, depth)})" for i in range(len(inv)))
        decrease = cursor + len(inv)
        cursor = decrease + 1
        budget = f"({bound} n {rank} {next_rank} ({cite(base)}) lim ({cite(decrease, depth)}) (of_nat-suc n))"
        return Leaf(
            f"({run} n {args} {updated})",
            tuple(
                f"goal{first + 3 + j} n {args} {updated} {before} {preserved} {budget}"
                for j in range(len(posts))
            ),
        )

    body_tree = transitions(loop.body, head, back_edge)
    if cursor + len(posts) != start + len(goals):
        raise ValueError("loop goals disagree with IR")
    recur = body_tree.value
    yes, no = (returned, recur) if op is ast.NotEq else (recur, returned)
    declarations = [
        f"""-- IR loop for {fn.name}
{run} : ℕ → ({args} {regs} : ℤ) → ℤ
{run} zero {args} {regs} = {returned}
{run} (suc n) {args} {regs} = cond {test} {yes} {no}""",
        f"""{bound} : (n : ℕ) (r t : ℤ) → (of_nat 0) ≤ r → r ≤ of_nat (suc n) → t < r → of_nat (suc n) ≡ of_nat n + (of_nat 1) → t ≤ of_nat n
{bound} n r t h a b e = omega linear""",
        f"""{init} : (x : ℤ) → of_nat (up x) ≡ x → x ≤ of_nat (up x)
{init} x h = omega linear""",
    ]
    initial_limit = (
        f"({init} {initial_rank} (of_nat-up {entries[inv.index(nonnegative)]}))"
    )
    value = f"({run} (up {initial_rank}) {args} {initial})"
    final = []
    offset = first + len(declarations) + len(posts)
    for j, post in enumerate(posts):
        induction = f"goal{first + len(declarations)}"
        theorem = f"goal{offset + j}"
        exit_proof = cite(cursor + j)
        motive = assertion(post, inputs | {"result": "r"})
        conclusion = assertion(post, inputs | {"result": f"({run} n {args} {regs})"})
        body = compose(body_tree, split, motive, j, 0)
        # At zero, omega must derive the exit premise from the invariant
        # and rank <= 0. At a successor it also has the guard's Boolean fact.
        pos, neg = (exit_proof, body) if op is ast.NotEq else (body, exit_proof)
        declarations.append(f"""{induction} : (n : ℕ) ({args} {regs} : ℤ) → {assumptions}{rank} ≤ of_nat n → {conclusion}
unfolding {run}
{induction} zero {facts} lim = {exit_proof}
{induction} (suc n) {facts} lim = {split} {test} {yes} {no} (λ r. {motive}) (λ yes. {pos}) (λ no. {neg})""")
        final.append(f"""-- IR contract for {fn.name}
{theorem} : ({args} : ℤ) → {premises}{assertion(post, inputs | {"result": value})}
{theorem} {args} {before} = {induction} (up {initial_rank}) {args} {initial} {before} {" ".join(entries)} {initial_limit}""")
    available[fn.name] = Certified(fn, value, offset)
    return declarations + final
