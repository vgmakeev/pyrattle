"""Straight-line integer arithmetic. Every Python divisor must be positive."""

import ast

from . import python_ir as ir
from .certificates import OutsideFragment, assertion, conjunction, integer
from .expressions import comparisons, scalar
from .heap_wp import bind
from .scalar_wp import Program, evidence
from .schemas import reject


def lower(stmts, lowerer) -> ir.Block:
    body = []
    for stmt in stmts:
        match stmt:
            case ast.Assign(
                targets=[ast.Name(id=name)], value=ast.Call(func=ast.Name()) as x
            ):
                body.append(ir.Assign(name, lowerer.value(x), stmt.lineno))
            case ast.Assign(targets=[ast.Name(id=name)], value=x):
                body.append(ir.Assign(name, scalar(x, division=True), stmt.lineno))
            case ast.Assert(test=test, msg=None):
                body.append(ir.Assert(comparisons(test, division=True), stmt.lineno))
            case ast.Return(value=ast.expr() as x) if stmt is stmts[-1]:
                body.append(ir.Return(scalar(x, division=True), stmt.lineno))
            case _:
                reject(stmt, "expected straight-line integer arithmetic")
    return tuple(body)


def operations(expr, env):
    if isinstance(expr, ir.Compare):
        yield from operations(expr.left, env)
        yield from operations(expr.right, env)
    if isinstance(expr, ir.Arithmetic):
        yield from operations(expr.left, env)
        yield from operations(expr.right, env)
        if expr.op in (ast.FloorDiv, ast.Mod):
            if isinstance(expr.right, int) and expr.right < 0:
                raise ValueError(
                    "negative divisor outside the positive-divisor fragment"
                )
            yield integer(expr.left, env), integer(expr.right, env)


def declarations(fn, names, first, targets):
    env = {k: f"x{i}" for i, k in enumerate(fn.info.parameters)}
    pre = [assertion(c, env) for p in fn.requires for c in p.claims]
    posts = [c for p in fn.ensures for c in p.claims]
    args = " ".join(env.values())
    steps = []
    guarded = set()

    def guard(expressions, scope):
        for item in expressions:
            for a, b in operations(item, scope):
                if (a, b) in guarded:
                    continue
                guarded.add((a, b))
                i = len(steps)
                steps.append((f"check ((of_nat 0) < {b})", "omega linear", f"d{i}"))
                # Materialize the Euclidean laws as proved facts. They also
                # handle variable divisors outside the linear arithmetic tactic.
                facts = f"((of_nat 0 ≤ ({a} % {b})) × (({a} % {b}) < {b}) × (({b} * ({a} / {b})) + ({a} % {b}) ≡ {a}))"
                proof = f"({names['div_laws']} {a} {b} d{i})"
                steps.append((f"check {facts}", proof, f"laws{i}"))

    tactic = "omega (linear, division)"
    scope = env.copy()
    for i, step in enumerate(fn.body):
        match step:
            case ir.Assign(key, ir.Call() as call):
                # Delay building the continuation until all later guards are known.
                steps.append((call, scope.copy(), f"v{i}"))
                scope[key] = f"v{i}"
            case ir.Assign(key, value):
                guard([value], scope)
                steps.append((f"assign {integer(value, scope)}", None, f"v{i}"))
                scope[key] = f"v{i}"
            case ir.Assert(cs):
                guard(cs, scope)
                steps.append(
                    (
                        f"check {conjunction([assertion(c, scope) for c in cs])}",
                        evidence(len(cs), tactic),
                        f"asserted{i}",
                    )
                )
            case ir.Return(value):
                guard([value], scope)
                val = integer(value, scope)
                guard(posts, env | {"result": val})
                break
            case _:
                raise OutsideFragment
    else:
        raise OutsideFragment
    program = Program(f"(done {val})", evidence(len(posts), tactic))
    for op, proof, var in reversed(steps):
        if isinstance(op, ir.Call):
            from .wp_calls import Summary, application

            if (
                isinstance(targets.get(op.name), Summary)
                and targets[op.name].layout.cells
            ):
                raise OutsideFragment

            def resume(value, _, child=program, var=var):
                if value == var:
                    return child
                raise OutsideFragment

            program = application(
                op, targets, names, proof, {}, "(λ j. [])", var, resume
            )
        elif proof is None:
            program = Program(
                f"({op} (λ {var}. {program.term}))",
                bind(program.proof, var, "ℤ", op.removeprefix("assign ")),
            )
        else:
            program = Program(
                f"({op} {program.term})", f"({proof}, (λ {var}. {program.proof}))"
            )
    post = conjunction([assertion(c, env | {"result": "r"}) for c in posts])
    code, prop, thm = [f"goal{first + i}" for i in range(3)]
    from .wp_calls import Direct

    targets[fn.name] = Direct(fn, code, prop, thm, pre)
    sig = f"({args} : ℤ)"
    hypotheses = "".join(f"{c} → " for c in pre)
    binders = " ".join(f"h{i}" for i in range(len(pre)))
    return [
        f"""-- Positive divisors for {fn.name}
abbrev {code} : {sig} → {names["code"]} ℤ
{code} {args} = {program.term}""",
        f"""abbrev {prop} : {sig} → ℤ → Type 0
{prop} {args} r = {post}""",
        f"""{thm} : {sig} → {hypotheses}{prop} {args} ({names["run"]} ({code} {args}))
{thm} {args} {binders} = {names["sound"]} ({code} {args}) ({prop} {args}) ({program.proof})""",
    ]
