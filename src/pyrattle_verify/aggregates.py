"""Structural sums and constructive, indexed witnesses for Python any."""

import ast

from . import python_ir as ir
from .certificates import (
    ListTerm,
    OutsideFragment,
    assertion,
    conjunction,
    integer,
    operands,
    pair,
)

_SUM = """abbrev {sum} : List ℤ → ℤ
{sum} [] = of_nat 0
{sum} (x ∷ xs) = x + {sum} xs

{sum_push} : (xs : List ℤ) (v : ℤ) → {sum} (xs ++ (v ∷ [])) ≡ {sum} xs + v
{sum_push} [] v =
  let e : {sum} ([] ++ (v ∷ [])) ≡ v + of_nat 0 = refl in
  let z : {sum} [] ≡ of_nat 0 = refl in
  omega (linear,e,z)
{sum_push} (x ∷ xs) v =
  let e : {sum} ((x ∷ xs) ++ (v ∷ [])) ≡ x + {sum} (xs ++ (v ∷ [])) = refl in
  let z : {sum} (x ∷ xs) ≡ x + {sum} xs = refl in
  omega (linear, e,z,{sum_push} xs v)

{sum_pos} : (xs : List ℤ) → ((k : ℕ) → k <ₙ length xs → of_nat 0 ≤ get_or xs k (of_nat 0)) → of_nat 0 ≤ {sum} xs
{sum_pos} [] h = omega linear
{sum_pos} (x ∷ xs) h =
  let head : of_nat 0 ≤ x = h 0 (omega lengths) in
  let tail : of_nat 0 ≤ {sum} xs = {sum_pos} xs (λ k bound. h (suc k) (omega lengths)) in
  omega linear"""

_ANY = """{split_any} : (b c : Bool) (A : Type 0) → (b ≡ true → A) → (c ≡ true → A) → (b || c) ≡ true → A
{split_any} true c A l r e = l refl
{split_any} false c A l r e = r e

abbrev {witness} : List ℤ → (ℤ → Bool) → Type 0
{witness} xs p = (k : ℕ) × (k <ₙ length xs) × (p (get_or xs k (of_nat 0)) ≡ true)

{find} : (xs : List ℤ) (p : ℤ → Bool) → any xs p ≡ true → {witness} xs p
unfolding any
{find} [] p h = absurd (false≢true h)
{find} (x ∷ xs) p h = {split_any} (p x) (any xs p) ({witness} (x ∷ xs) p)
  (λ e. (0, omega lengths, e))
  (λ e. let w : {witness} xs p = {find} xs p e in
    (suc w.0, omega (lengths, w.1), w.2)) h

{right_true} : (a b : Bool) → b ≡ true → (a || b) ≡ true
{right_true} true b h = refl
{right_true} false b h = h

{found} : (xs : List ℤ) (p : ℤ → Bool) (k : ℕ) → k <ₙ length xs → p (get_or xs k (of_nat 0)) ≡ true → any xs p ≡ true
unfolding any
{found} [] p k lt h =
  let impossible : (of_nat 0) ≢ (of_nat 0) = omega (linear,lengths) in
  absurd (impossible refl)
{found} (x ∷ xs) p zero lt h = ap (λ b. b || any xs p) h
{found} (x ∷ xs) p (suc k) lt h = {right_true} (p x) (any xs p) ({found} xs p k (omega lengths) h)"""


def helpers(first, names, *, existential=False):
    source = _ANY if existential else _SUM
    keys = (
        ("split_any", "witness", "find", "right_true", "found")
        if existential
        else ("sum", "sum_push", "sum_pos")
    )
    bindings = {key: f"goal{first + i}" for i, key in enumerate(keys)}
    return source.format(**bindings).split("\n\n"), names | bindings


def declarations(fn, names, first, targets):
    from .scalar_wp import Program
    from .wp_calls import Direct

    if (
        len(fn.ensures) != 1
        or len(fn.body) != 1
        or any(p.universals or p.guarded or p.when or p.skip_if for p in fn.requires)
    ):
        raise OutsideFragment
    params = fn.info.parameters
    xs = [f"x{i}" for i in range(len(params))]
    sig = " ".join(
        f"({x} : {'ℤ' if k == 'int' else 'List ℤ'})"
        for x, k in zip(xs, params.values(), strict=True)
    )
    args = " ".join(xs)
    env = {
        k: x if params[k] == "int" else ListTerm(x)
        for k, x in zip(params, xs, strict=True)
    }
    pre = [assertion(c, env) for p in fn.requires for c in p.claims]
    bounds = []

    def query(q, invert):
        sequence = env.get(q.owner)
        if not isinstance(sequence, ListTerm) or q.lower not in (None, 0):
            raise OutsideFragment
        base = sequence.value
        if q.upper is not None:
            limit = integer(q.upper, env)
            bounds.extend(
                [f"(of_nat 0 ≤ {limit})", f"({limit} ≤ of_nat (length {base}))"]
            )
            base = f"(take (up {limit}) {base})"
        a, op, b = operands(q.claim, env | {"$element": "z"})
        test = {ast.Lt: "ltb", ast.LtE: "leb", ast.Eq: "eqb", ast.NotEq: "eqb"}[op]
        value = f"({test} {a} {b})"
        if op is ast.NotEq:
            value = f"(cond {value} false true)"
        if invert:
            value = f"(cond {value} false true)"
        return f"{base} (λ z. {value})"

    opposite = fn.ensures[0].counterexample
    spec = query(fn.ensures[0].exists, opposite)
    forwarded = None
    match fn.body[0]:
        case ir.Return(ir.Call() as call):
            target = targets.get(call.name)
            if not isinstance(target, Direct) or target.result != "Bool":
                raise OutsideFragment
            forwarded = target.invoke(
                call,
                names,
                env,
                {},
                None,
                "answer",
                lambda value, _: Program(f"(done {value})", "factsanswer"),
            )
            result = ""
        case ir.ReturnBool(ir.Exists(q, negated)):
            result = f"(any {query(q, negated)})"
            if negated:
                result = f"(cond {result} false true)"
        case ir.ReturnBool(bool() as flag):
            result = "true" if flag else "false"
        case _:
            raise OutsideFragment
    proof = f"({names['find']} {spec}, (λ w. {names['found']} {spec} w.0 w.1 w.2))"
    term = f"(done {result})"
    extra = []
    if forwarded is not None:
        term, proof = forwarded.term, forwarded.proof
    elif opposite:
        negate = f"goal{first}"
        extra.append(f"""{negate} : (b : Bool) → ((cond b false true ≡ false → b ≡ true) × (b ≡ true → cond b false true ≡ false))
{negate} true = ((λ _. refl), (λ _. refl))
{negate} false = ((λ e. absurd (false≢true (sym e))), (λ e. absurd (false≢true e)))""")
        proof = f"((λ h. {names['find']} {spec} (({negate} (any {spec})).0 h)), (λ w. ({negate} (any {spec})).1 ({names['found']} {spec} w.0 w.1 w.2)))"
    if bounds:
        bounds = list(dict.fromkeys(bounds))
        term = f"(check {conjunction(bounds)} {term})"
        proof = f"({pair(['omega (linear,lengths)'] * len(bounds))}, (λ safe. {proof}))"
    exists = f"({names['witness']} {spec})"
    premises = "".join(f"{c} → " for c in pre)
    binders = " ".join(f"h{i}" for i in range(len(pre)))
    label, prop, theorem = (f"goal{first + len(extra) + i}" for i in range(3))
    flag = "false" if opposite else "true"
    targets[fn.name] = Direct(fn, label, prop, theorem, pre, "Bool")
    return [
        *extra,
        f"""-- Existential WP for {fn.name}
abbrev {label} : {sig} → {names["code"]} Bool
{label} {args} = {term}""",
        f"""abbrev {prop} : {sig} → Bool → Type 0
{prop} {args} out = (out ≡ {flag} → {exists}) × ({exists} → out ≡ {flag})""",
        f"""{theorem} : {sig} → {premises}{prop} {args} ({names["run"]} ({label} {args}))
{theorem} {args} {binders} =
  {names["sound"]} ({label} {args}) ({prop} {args}) {proof}""",
    ]
