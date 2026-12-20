"""Conditional WP theorems for values that have passed schema validation."""

from dataclasses import dataclass
from itertools import count

from . import python_ir as ir
from .certificates import OutsideFragment, assertion, conjunction, integer, pair
from .scalar_wp import Program, branch, evidence, project
from .validation_certificates import bounds, forwarded_columns, postconditions


@dataclass(frozen=True)
class Validated:
    fn: ir.Definition
    program: str
    prop: str
    theorem: str


def candidate(fn):
    if fn.info.refined or fn.info.disjoint:
        return False
    return bool(
        fn.info.model_wp
        or fn.info.validate_call
        or fn.info.validations
        or fn.info.annotated
    )


def decision(fn, test, env):
    if len(fn.ensures) != 1 or not fn.ensures[0].guarded:
        raise OutsideFragment
    contract = fn.ensures[0]
    claims = [assertion(c, env) for c in contract.claims]
    accepted = "((cond out (of_nat 1) (of_nat 0)) ≡ (of_nat 1))"
    post = [f"({accepted} → {c})" for c in claims]
    tactic = "omega (linear, division)" if fn.info.model_wp else "omega linear"
    proof = [f"(λ yes. {tactic})" for _ in claims]
    if contract.exact:
        post.append("(" + " → ".join([*claims, accepted]) + ")")
        args = " ".join(f"c{i}" for i in range(len(claims)))
        proof.append(f"(λ {args}. {tactic})")
    leaf = pair(proof)
    body = branch(
        test, Program("(done true)", leaf), Program("(done false)", leaf), env, count()
    )
    return body, conjunction(post)


def declarations(fn, names, first, available, targets):
    if fn.info.model_wp and not fn.info.boolean:
        from .model_wp import declarations as record_program

        return record_program(fn, names, first, targets)
    if (
        len(fn.body) != 1
        or not fn.info.columns
        or any(p.when or p.skip_if is not None for p in (*fn.requires, *fn.ensures))
    ):
        raise OutsideFragment
    env = {k: f"x{i}" for i, k in enumerate(fn.info.columns)}
    args = " ".join(env.values())
    pre = [
        assertion(c, env)
        for c in bounds(fn) + [c for p in fn.requires for c in p.claims]
    ]
    if not pre:
        raise OutsideFragment
    result = "Bool" if fn.info.boolean else "ℤ"
    match fn.body[0]:
        case ir.ReturnBool(test) if fn.info.boolean and not fn.info.validations:
            body, predicate = decision(fn, test, env)
        case ir.Return(ir.Call() as call) if fn.info.validations and fn.info.boolean:
            target = available.get(call.name)
            if target is None or target.fn.requires or fn.requires or fn.ensures:
                raise OutsideFragment
            fields = forwarded_columns(fn, call, target.fn.info)
            actual = " ".join(env[k] for k in fields)
            scope = dict(
                zip(target.fn.info.columns, (env[k] for k in fields), strict=True)
            )
            required = [assertion(c, scope) for c in bounds(target.fn)]
            predicate = f"({target.prop} {actual} out)"
            params = " ".join(project("req", len(required)))
            body = Program(
                f"(call Bool ({names['run']} ({target.program} {actual})) {conjunction(required)} ({target.prop} {actual}) (λ b. done b))",
                f"({evidence(len(required))}, (λ req. {target.theorem} {actual} {params}), (λ b exact. exact))",
            )
        case ir.Return((ir.Arithmetic() | ir.Read() | int()) as value) if (
            not fn.info.boolean and not fn.info.validations
        ):
            post = [assertion(c, env | {"result": "out"}) for c in postconditions(fn)]
            if not post:
                raise OutsideFragment
            predicate = conjunction(post)
            body = Program(f"(done {integer(value, env)})", evidence(len(post)))
        case _:
            raise OutsideFragment
    label, prop, theorem = (f"goal{first + i}" for i in range(3))
    binders = [f"p{i}" for i in range(len(pre))]
    premises = "".join(f"{c} → " for c in pre)
    available[fn.name] = Validated(fn, label, prop, theorem)
    return [
        f"""-- Validated WP program for {fn.name}
abbrev {label} : ({args} : ℤ) → {names["code"]} {result}
{label} {args} = (check {conjunction(pre)} {body.term})""",
        f"""abbrev {prop} : ({args} : ℤ) → {result} → Type 0
{prop} {args} out = {predicate}""",
        f"""-- WP for {fn.name} assuming successful validation
{theorem} : ({args} : ℤ) → {premises}{prop} {args} ({names["run"]} ({label} {args}))
{theorem} {args} {" ".join(binders)} =
  {names["sound"]} ({label} {args}) ({prop} {args}) ({pair(binders)}, (λ validated. {body.proof}))""",
    ]
