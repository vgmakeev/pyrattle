"""Instantiate the total recursion theorem with an open recursive IR body."""

from itertools import count

from . import python_ir as ir
from .certificates import ListTerm, OutsideFragment, conjunction, integer, pair
from .heap_wp import access, all_proof, bind, contract, universal
from .scalar_wp import Program, branch, project

_ARITH = (
    "first_of (omega (linear, lengths), grind (linear, lengths, elements, one_part))"
)


def declarations(fn, names, first, targets):
    params = fn.info.parameters
    state = conjunction(["ℤ" if k == "int" else "List ℤ" for k in params.values()])
    fields = dict(zip(params, project("x", len(params)), strict=True))
    lists = {k: v for k, v in fields.items() if params[k] == "list[int]"}
    env = fields | {k: ListTerm(v) for k, v in lists.items()}
    pre, post, measure, body, theorem = (f"goal{first + i}" for i in range(5))
    serial = count()
    tactic = _ARITH if lists else "omega linear"

    def spec(predicates, scope, inputs):
        terms = []
        proofs = []
        for p in predicates:
            bounds = []
            terms.extend(
                contract(c, scope, lists, None, names, bounds) for c in p.claims
            )
            proofs.extend([tactic] * len(p.claims))
            for q in p.universals:
                terms.append(universal(q, scope, lists, names, bounds))
                proofs.append(None if inputs else all_proof(q))
            if bounds or p.skip_if or p.guarded or p.when:
                raise OutsideFragment
        if not terms:
            return "(true ≡ true)", "refl"
        facts = project("hx", len(terms))
        return conjunction(terms), pair([t or facts[i] for i, t in enumerate(proofs)])

    domain, entry = spec(fn.requires, env, True)
    ensures, finish = spec(fn.ensures, env | {"result": "r"}, False)
    rank = integer(fn.rank, env)

    def encode(block, scope):
        if not block:
            raise OutsideFragment
        step, *rest = block
        i = next(serial)
        v = f"v{i}"
        match step:
            case ir.Branch(test, yes, no):
                return branch(
                    test,
                    encode([*yes, *rest], scope),
                    encode([*no, *rest], scope),
                    scope,
                    serial,
                )
            case ir.Return(ir.Call() as call) | ir.Assign(value=ir.Call() as call):
                if call.name != fn.name or len(call.args) != len(params):
                    raise OutsideFragment
                args = []
                for key, expr in zip(params, call.args, strict=True):
                    if key in lists:
                        if not isinstance(expr, ir.Read) or expr.name != key:
                            raise OutsideFragment
                        args.append(lists[key])
                    elif expr is not None:
                        args.append(integer(expr, scope))
                    else:
                        raise OutsideFragment
                actual = pair(args)
                child = (
                    Program(f"(done {v})", finish)
                    if isinstance(step, ir.Return)
                    else encode(rest, scope | {step.name: v})
                )
                return Program(
                    f"(call ℤ (f {actual}) (({pre} {actual}) × ({measure} {actual} < {measure} x)) "
                    f"({post} {actual}) (λ {v}. {child.term}))",
                    f"(({entry}, {tactic}), (λ req. ih {actual} req.0 req.1), (λ {v} result{i}. {child.proof}))",
                )
            case ir.Assign(key, ir.Index(owner, default=None) as read) if (
                owner.name in lists
            ):
                child = encode(rest, scope | {key: v})
                return access(
                    read, scope, "0", f"(λ j. {lists[owner.name]})", v, child, i, names
                )
            case ir.Assign(key, value):
                literal = integer(value, scope)
                child = encode(rest, scope | {key: v})
                return Program(
                    f"(assign {literal} (λ {v}. {child.term}))",
                    bind(child.proof, v, "ℤ", literal),
                )
            case ir.Return(value):
                return Program(f"(done {integer(value, scope)})", finish)
            case _:
                raise OutsideFragment

    program = encode(fn.body, env)
    from .wp_calls import Ranked

    proofs = [
        proof
        for p in fn.requires
        for proof in ([tactic] * len(p.claims) + [all_proof(q) for q in p.universals])
    ]
    targets[fn.name] = Ranked(
        state, pre, post, measure, body, theorem, pair(proofs) if proofs else "refl"
    )
    return [
        f"""-- Recursive WP domain for {fn.name}
abbrev {pre} : {state} → Type 0
{pre} x = {domain}""",
        f"""abbrev {post} : {state} → ℤ → Type 0
{post} x r = {ensures}""",
        f"""abbrev {measure} : {state} → ℤ
{measure} x = {rank}""",
        f"""-- Recursive WP body for {fn.name}
abbrev {body} : {state} → ({state} → ℤ) → {names["code"]} ℤ
{body} x f = {program.term}""",
        f"""-- Total WP for {fn.name}
{theorem} : (x : {state}) → {pre} x → {post} x ({names["recur"]} {state} (up ({measure} x)) {body} x)
{theorem} = {names["total"]} {state} {body} {pre} {post} {measure}
  (λ x hx. {tactic}) (λ x hx f ih. {program.proof})""",
    ]
