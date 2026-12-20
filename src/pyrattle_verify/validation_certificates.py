"""AnTT certificates conditional on successful validation.

The trusted frontend interprets Pydantic declarations, flattens frozen records
and assigns ordinal codes to literals. The theorems quantify over those fields
and assume the schema bounds. Neither JSON parsing nor Pydantic is proved.
"""

import ast
import re
from dataclasses import dataclass, replace

from . import python_ir as ir
from .certificates import (
    Certified,
    Encoder,
    Fork,
    Leaf,
    OutsideFragment,
    assertion,
    compose,
    integer,
    operands,
)


@dataclass(frozen=True)
class Decision:
    fn: ir.Definition
    first: int
    claims: tuple[str, ...]


def bounds(fn):
    return [
        ir.Compare(ir.Read(name, fn.lineno), op, n)
        for name, col in fn.info.columns.items()
        for op, n in col.bounds
    ]


def decision(
    fn, test, env, inputs, start, first, split, goals
) -> tuple[list[str], list[tuple[str, str]]]:
    # Restrict to a conjunction of comparisons with a single guarded
    # postcondition. Each short-circuit rejection contributes one path goal.
    if len(fn.ensures) != 1 or not fn.ensures[0].guarded or fn.info.output.bounds:
        raise OutsideFragment
    match test:
        case ir.Compare():
            parts = [test]
        case ir.Junction(True, items):
            parts = [item for item in items if item is not True]
            if not parts or not all(isinstance(item, ir.Compare) for item in parts):
                raise OutsideFragment
        case _:
            raise OutsideFragment
    exact = fn.ensures[0].exact
    claims = [assertion(c, env) for c in fn.ensures[0].claims]
    binders = " ".join(f"c{j}" for j in range(len(claims)))
    if len(goals) != len(parts) + len(claims):
        raise ValueError("unexpected decision path count")
    zero, one = "(of_nat 0)", "(of_nat 1)"

    def cite(i, depth):
        # A bare comparison emits its accepting goals first. Short-circuit
        # conjunctions emit each rejecting branch before the accepting leaf.
        if isinstance(test, ir.Compare):
            i = len(claims) if i == 0 else i - 1
        return f"goal{start + i} {inputs}" + " (omega linear)" * depth

    # The last path passed every guard. Use its proof of each claim.
    tree = Leaf(
        one,
        tuple(
            f"λ accepted. {cite(len(parts) + j, len(parts))}"
            for j in range(len(claims))
        )
        + ((f"λ {binders}. refl",) if exact else ()),
    )
    helper = f"goal{first}"
    for i in reversed(range(len(parts))):
        a, op, b = operands(parts[i], env)
        kind = {ast.Eq: "eqb", ast.NotEq: "eqb", ast.Lt: "ltb", ast.LtE: "leb"}[op]
        # A rejected path computes zero. An assumption of acceptance would
        # imply zero equals one. Typecheck the corresponding path proof too.
        reject = Leaf(
            zero,
            (
                ("λ accepted. omega linear",) * len(claims)
                + (f"λ {binders}. {cite(i, i + 1)} {binders}",)
            )
            if exact
            else tuple(
                f"λ accepted. {helper} ({zero} ≡ {zero}) ({cite(i, i + 1)}) {claim} (omega linear)"
                for claim in claims
            ),
        )
        yes, no = (reject, tree) if op is ast.NotEq else (tree, reject)
        tree = Fork(f"({kind} {a} {b})", yes, no)
    evidence = [
        f"{helper} : (p : Type 0) → p → (q : Type 0) → q → q\n{helper} p h q k = k"
    ]
    theorems = []
    for j, claim in enumerate(claims):
        motive = f"(r ≡ {one}) → {claim}"
        proof = compose(tree, split, motive, j, 0)
        theorems.append((f"({tree.value} ≡ {one}) → {claim}", proof))
    if exact:
        # The converse is a separate theorem and is forwarded at the JSON boundary.
        premise = "".join(f"{claim} → " for claim in claims)
        motive = f"{premise}(r ≡ {one})"
        proof = compose(tree, split, motive, len(claims), 0)
        theorems.append((f"{premise}({tree.value} ≡ {one})", proof))
        evidence.clear()
    return evidence, theorems


def forwarded_columns(fn, call, layout):
    """Match every validated model and column before forwarding a decision."""
    forwarded = set()
    mapping = {}
    for name, arg in zip(layout.parameters, call.args, strict=True):
        if (
            not isinstance(arg, ir.Read)
            or name not in layout.records
            or layout.records[name] != fn.info.records.get(arg.name)
        ):
            raise OutsideFragment
        forwarded.add(arg.name)
        for dest in layout.names(name):
            source = arg.name + "." + dest.partition(".")[2]
            if layout.columns[dest] != fn.info.columns.get(source):
                raise OutsideFragment
            mapping[dest] = source
    if any(
        v["binding"] not in forwarded or v["target"] != call.name
        for v in fn.info.validations
    ):
        raise OutsideFragment
    return [mapping[k] for k in layout.columns]


def handoff(fn, call, env, available):
    """Instantiate the target's decision theorems at the forwarded fields."""
    target = available.get(call.name)
    if (
        not isinstance(target, Decision)
        or fn.requires
        or fn.ensures
        or not fn.info.boolean
        or target.fn.requires
    ):
        raise OutsideFragment
    source_names = forwarded_columns(fn, call, target.fn.info)
    args = [env[name] for name in source_names]
    assumptions = [c.left.name for c in bounds(fn)]
    for source in source_names:
        args.extend(f"p{i}" for i, name in enumerate(assumptions) if name == source)
    return [
        (
            re.sub(r"\bx([0-9]+)\b", lambda m: args[int(m[1])], claim),
            f"goal{target.first + j} {' '.join(args)}",
        )
        for j, claim in enumerate(target.claims)
    ]


def postconditions(fn):
    if any(p.guarded for p in fn.ensures):
        raise OutsideFragment
    return [
        *(
            ir.Compare(ir.Read("result", fn.lineno), op, n)
            for op, n in fn.info.output.bounds
        ),
        *(c for pred in fn.ensures for c in pred.claims),
    ]


def scalar_handoff(fn, call, env, pre, start, goals, first, available):
    """Use the scalar call encoder for validated fields and cite all input bounds."""
    target = available.get(call.name)
    if (
        not isinstance(target, Certified)
        or fn.info.boolean
        or any(p.when for p in target.definition.ensures)
    ):
        raise OutsideFragment
    encoder = Encoder(start, goals, env, available, [], first)
    results = {}
    facts = [f"p{i}" for i in range(len(pre))]
    result = encoder.call(call, env, results, facts)
    if fn.info.validations:
        # The boundary inherits the callee's postconditions on the forwarded fields.
        params = target.definition.info.parameters
        fields = {
            k: integer(arg, env) for k, arg in zip(params, call.args, strict=True)
        }
        claims = [c for p in target.definition.ensures for c in p.claims]
        proofs = facts[len(pre) :]
    else:
        fields = env
        claims = postconditions(fn)
        proofs = [encoder.cite(results, facts) for _ in claims]
    if not claims or encoder.position != len(goals):
        raise OutsideFragment
    return [
        (assertion(c, dict(fields, result=result)), proof)
        for c, proof in zip(claims, proofs, strict=True)
    ]


def certificates(fn, start, goals, split, first, available) -> list[str]:
    if (
        len(fn.body) != 1
        or not fn.info.columns
        or any(p.skip_if is not None for p in (*fn.requires, *fn.ensures))
    ):
        raise OutsideFragment
    env = {name: f"x{i}" for i, name in enumerate(fn.info.columns)}
    args = " ".join(env.values())
    pre = bounds(fn) + [c for pred in fn.requires for c in pred.claims]
    inputs = " ".join([args, *(f"p{i}" for i in range(len(pre)))])
    premises = "".join(f"{assertion(c, env)} → " for c in pre)
    evidence = []
    match fn.body[0]:
        case ir.Return(ir.Call() as call) if not fn.info.boolean:
            theorems = scalar_handoff(
                fn, call, env, pre, start, goals, first, available
            )
        case ir.Return(ir.Call() as call) if fn.info.validations and not goals:
            theorems = handoff(fn, call, env, available)
        case ir.ReturnBool(test) if fn.info.boolean and not fn.info.validations:
            evidence, theorems = decision(
                fn, test, env, inputs, start, first, split, goals
            )
            available[fn.name] = Decision(
                fn, first + len(evidence), tuple(claim for claim, _ in theorems)
            )
        case ir.Return(value) if not fn.info.boolean and not fn.info.validations:
            result = integer(value, env)
            posts = postconditions(fn)
            if not posts or len(posts) != len(goals):
                raise OutsideFragment
            if all(kind == "int" for kind in fn.info.parameters.values()):
                # Bind Pydantic bounds in the same order as symbolic.call.
                def clauses(items):
                    return (ir.Predicate(frozenset(), tuple(items), False, fn.lineno),)

                flat = replace(fn, requires=clauses(pre), ensures=clauses(posts))
                available[fn.name] = Certified(flat, result, first)
            theorems = [
                (assertion(c, dict(env, result=result)), f"goal{start + i} {inputs}")
                for i, c in enumerate(posts)
            ]
        case _:
            raise OutsideFragment
    assumption = (
        " assuming successful validation"
        if fn.info.validate_call or fn.info.validations
        else ""
    )
    for claim, proof in theorems:
        name = f"goal{first + len(evidence)}"
        evidence.append(
            f"-- IR contract for {fn.name}{assumption}\n{name} : ({args} : ℤ) → {premises}{claim}\n{name} {inputs} = {proof}"
        )
    return evidence
