"""Instantiate the generic Code, check and sound rules at an integer and final row list."""

import ast

from . import python_ir as ir
from .certificates import assertion, conjunction, integer, pair
from .scalar_wp import evidence, project

_TAC = "grind (linear, lengths, elements, one_part)"


def declarations(fn, names, first):
    r = fn.info.rows
    owner = r.owner
    width = len(r.fields)
    row_type = conjunction(["ℤ"] * width)
    default = pair(["(of_nat 0)"] * width)
    seq = f"(List {row_type})"
    sig = " ".join(
        f"(x{i} : {seq if k == owner else 'ℤ'})"
        for i, k in enumerate(fn.info.parameters)
    )
    env = {k: f"x{i}" for i, k in enumerate(fn.info.parameters)}
    args = " ".join(env.values())
    xs = env.pop(owner)
    env[owner + ".size"] = f"(of_nat (length {xs}))"
    old = "old_" + owner

    def fields(x):
        return dict(zip(("$" + k for k in r.fields), project(x, width), strict=True))

    def conditions(cs):
        return [assertion(c, fields("row")) for c in cs] or ["(true ≡ true)"]

    def pred(cs):
        return f"(λ row. {conjunction(conditions(cs))})"

    before = r.domain + r.before
    after = r.domain + r.after
    p, q = pred(before), pred(after)
    each = names["each"]
    pre = [f"({each} {row_type} {p} {xs})"]
    pre.extend(assertion(c, env) for spec in fn.requires for c in spec.claims)
    checks = []

    def index(v, ys, bounds):
        x = integer(v, env)
        n = f"(length {ys})"
        bounds.extend([f"((of_nat 0) - (of_nat {n}) ≤ {x})", f"({x} < (of_nat {n}))"])
        return f"(cond (ltb {x} (of_nat 0)) ({n} -ₙ down {x}) (up {x}))"

    updated = xs
    value = pair([integer(v, env) for v in r.values]) if r.values else ""
    idx = None
    if r.values:
        slots = dict(
            zip(
                ("$" + k for k in r.fields),
                [integer(v, env) for v in r.values],
                strict=True,
            )
        )
        checks.extend(assertion(c, slots) for c in r.domain)
        if r.index is None:
            updated = f"({xs} ++ ({value} ∷ []))"
        else:
            idx = index(r.index, xs, checks)
            updated = f"(set {xs} {idx} {value})"
            checks.append(f"({idx} <ₙ length {xs})")

    weights = {}

    def scope(ys, bounds):
        values = env | {
            owner + ".size": f"(of_nat (length {ys}))",
            old + ".size": env[owner + ".size"],
        }
        for k, (source, expr) in r.weights.items():
            f = f"(λ row. {integer(expr, fields('row'))})"
            weights[f] = expr
            values[k] = (
                f"({names['total']} {row_type} {f} {xs if source == old else ys})"
            )
        for k, (source, i, attr) in r.reads.items():
            target = xs if source == old else ys
            pos = index(i, target, bounds)
            values[k] = fields(f"(get_or {target} {pos} {default})")["$" + attr]
        return values

    statement = fn.body[-1]
    assert isinstance(statement, ir.Return)
    ret = integer(statement.value, scope(updated, checks))
    term = f"(done ({ret}, {updated}))"
    bounds = []
    output = scope("out.1", bounds) | {"result": "out.0"}
    post = [assertion(c, output) for spec in fn.ensures for c in spec.claims]
    inv = f"({each} {row_type} {q} out.1)"
    proof = f"{names['preserve']} {row_type} {p} {q} (λ row valid. {evidence(len(after), _TAC)}) {xs} h0"
    if value:
        op = names["store" if idx else "grow"]
        proof = f"{op} {row_type} {q} {xs} {idx or ''} {value} ({proof}) ({evidence(len(after), _TAC)})"

    facts = []
    positive = []
    for f, expr in weights.items():
        if value:
            if idx:
                facts.append(
                    f"{names['replace']} {row_type} {f} {xs} {idx} {value} {default} (grind (linear,lengths,one_part))"
                )
            else:
                facts.append(f"{names['append']} {row_type} {f} {xs} {value}")
        lemma = (
            "mul_nonneg (omega linear) (omega linear)"
            if isinstance(expr, ir.Arithmetic) and expr.op is ast.Mult
            else "omega linear"
        )
        positive.append(
            f"{names['positive']} {row_type} {f} {p} (λ row valid. {lemma}) {xs} h0"
        )
    tactics = [_TAC, "omega (linear,lengths" + "".join(", " + f for f in facts) + ")"]
    tactics.extend(f"omega (linear, {f})" for f in positive)
    tactic = "first_of (" + ", ".join(tactics) + ")"
    proof = pair([proof] + [_TAC] * len(bounds) + [tactic] * len(post))
    if checks:
        term = f"(check {conjunction(checks)} {term})"
        proof = f"({evidence(len(checks), _TAC)}, (λ safe. {proof}))"
    prog, prop, thm = (f"goal{first + i}" for i in range(3))
    result = f"(ℤ × {seq})"
    premises = "".join(f"{x} → " for x in pre)
    hs = " ".join(f"h{i}" for i in range(len(pre)))
    return [
        f"""-- Row program for {fn.name}
abbrev {prog} : {sig} → {names["code"]} {result}
{prog} {args} = {term}""",
        f"""abbrev {prop} : {sig} → {result} → Type 0
{prop} {args} out = {conjunction([inv, *bounds, *post])}""",
        f"""{thm} : {sig} → {premises}{prop} {args} ({names["run"]} ({prog} {args}))
{thm} {args} {hs} = {names["sound"]} ({prog} {args}) ({prop} {args}) ({proof})""",
    ]
