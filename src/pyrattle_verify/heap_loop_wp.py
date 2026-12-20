"""Build the step and exit programs of a heap-carrying while."""

import ast
from dataclasses import replace

from . import python_ir as ir
from .certificates import OutsideFragment, conjunction, pair
from .scalar_wp import Program, project


def expand_reads(stmt, index):
    """Turn embedded subscripts into explicit, bounds-checked loads."""
    prefix = []

    def lower(expr):
        match expr:
            case ir.Item(owner, int(key)):
                name = f"$load{index}_{len(prefix)}"
                prefix.append(
                    ir.Assign(name, ir.Index(owner, key, owner.lineno), owner.lineno)
                )
                return ir.Read(name, owner.lineno)
            case ir.Arithmetic(a, op, b):
                return ir.Arithmetic(lower(a), op, lower(b))
            case _:
                return expr

    match stmt:
        case ir.Store(owner, key, value, line, op) if op is not None:
            # A dynamic augmented store reads before evaluating the RHS.
            # Its index in this fragment is a pure integer expression.
            if key is None or isinstance(key, str):
                raise OutsideFragment
            var = f"$aug{index}"
            prefix.append(ir.Assign(var, ir.Index(owner, key, line), line))
            stmt = replace(
                stmt,
                value=ir.Arithmetic(ir.Read(var, line), op, lower(value)),
                augmented=None,
            )
        case ir.Assign() | ir.Store() | ir.Return():
            stmt = replace(stmt, value=lower(stmt.value))
        case ir.Branch(ir.Compare(a, op, b)):
            stmt = replace(stmt, test=ir.Compare(lower(a), op, lower(b)))
        case _:
            return None
    if prefix:
        return [*prefix, stmt]


def effects(loop):
    """Account for all step outputs, including pop destinations on either arm."""
    writes = set()
    keys = []

    def visit(block):
        for stmt in block:
            match stmt:
                case ir.Assign(name, value):
                    writes.add(name)
                    if isinstance(value, ir.Call):
                        keys.append(None)
                case ir.Store(_, key):
                    keys.append(key)
                case ir.Pop(_, target):
                    if target is not None:
                        writes.add(target)
                    keys.append(None)
                case ir.Branch(_, yes, no):
                    visit(yes)
                    visit(no)
                case ir.Loop(body=body):
                    visit(body)
                case ir.Call():
                    keys.append(None)
                case ir.Assert():
                    continue
                case _:
                    raise OutsideFragment

    visit(loop.body)
    if writes != set(loop.writes):
        raise OutsideFragment
    return keys


def frame(loop, layout, refs, heap, at):
    """Conjecture shape and untouched slots. Both entry and step must prove them."""
    keys = effects(loop)
    if None in keys:
        return []
    n = layout.fn.info.list_size
    facts = []
    for name, addr in refs.items():
        if isinstance(name, tuple):
            raise OutsideFragment
        # Local allocations also have a stable address. An alias references
        # the very same cell, so its length needs no second equation.
        if not addr.isdecimal():
            continue
        before, after = f"({heap} {addr})", f"({at} {addr})"
        facts.append(f"(length {after} ≡ length {before})")
        if (
            n
            and name in layout.fn.info.parameters
            and all(type(k) is int for k in keys)
        ):
            for j in range(n):
                if j not in keys and j - n not in keys:
                    facts.append(
                        f"((get_or {after} {j} (of_nat 0)) ≡ (get_or {before} {j} (of_nat 0)))"
                    )
    return facts


def loop_program(loop, env, refs, heap, layout, i, iteration, visit) -> Program:
    from .heap_wp import all_proof, contract, renderer, universal

    names = layout.names
    writes = loop.writes
    if any(not isinstance(env.get(k), str) for k in writes):
        raise OutsideFragment
    u = f"u{i}"
    state = conjunction([names["heap"], *(["ℤ"] * len(writes))])
    initial = pair([heap, *(env[k] for k in writes)])
    at, *values = project(u, len(writes) + 1)
    scope = env | dict(zip(writes, values, strict=True))
    snapshots = {k: f"({at} {a})" for k, a in refs.items()}
    bounds = []
    render = renderer(scope, snapshots, None, names, bounds)
    test = loop.test
    left, right = render(test.left), render(test.right)
    if test.op in (ast.Gt, ast.GtE):
        left, right = right, left
    compare = {
        ast.Lt: "ltb",
        ast.LtE: "leb",
        ast.Gt: "ltb",
        ast.GtE: "leb",
        ast.Eq: "eqb",
    }.get(test.op)
    if compare is None:
        raise OutsideFragment
    guard = f"({compare} {left} {right})"
    rank = render(loop.measure)
    claims = [
        contract(c, scope, snapshots, None, names, bounds) for c in loop.invariant
    ]
    quantified = [
        universal(q, scope, snapshots, names, bounds) for q in loop.universals
    ]
    clauses = [*dict.fromkeys(bounds), *claims, *frame(loop, layout, refs, heap, at)]
    invariant = conjunction(clauses + quantified)
    tactic = "first_of (omega (linear, lengths), grind (linear, lengths, elements, one_part))"
    if layout.fn.info.summation:
        tactic = f"omega (linear, lengths, {names['sum_push']})"
    establish = pair([tactic] * len(clauses) + [all_proof(q) for q in loop.universals])

    def finish_step(after, end_heap):
        output = pair([end_heap, *(after[k] for k in writes)])
        return Program(f"(done {output})", f"({establish}, {tactic})")

    body = iteration(scope, at, finish_step)
    exit_program = visit(scope=scope, state=at, writes=())
    return Program(
        f"(while {state} {initial} (λ {u}. {guard}) (λ {u}. {body.term}) "
        f"(λ {u}. {invariant}) (λ {u}. {rank}) (λ {u}. {exit_program.term}))",
        f"({establish}, (λ {u} inv{i}. {tactic}), (λ {u} inv{i} yes{i}. {tactic}), "
        f"(λ {u} inv{i} yes{i}. {body.proof}), (λ {u} inv{i} no{i}. {exit_program.proof}))",
    )
