"""Finite Python maps represented by total functions with point updates."""

import ast
from itertools import count, islice, product
from operator import eq, ge, gt, le, lt, ne

from . import python_ir as ir
from .certificates import OutsideFragment, conjunction, integer, pair
from .expressions import read
from .models.text import TEXT
from .scalar_wp import Program, evidence
from .schemas import Layout, reject


class Lookup(ast.operator): ...


class Default(ast.operator): ...


class Contains(ast.operator): ...


def applies(fn):
    kinds = {
        ast.unparse(a.annotation) for a in fn.args.args if a.annotation is not None
    }
    return bool(
        kinds & {"set[int]", "set[str]", "dict[int, int]"}
        or {"dict[str, int]", "str"} <= kinds
    )


def lower(fn, imported) -> ir.Definition:
    from .frontend import parameters

    args = parameters(fn.args, fn)
    if (
        not args
        or "result" in args
        or fn.type_params
        or fn.returns is None
        or ast.unparse(fn.returns) not in {"int", "bool"}
    ):
        reject(fn, "expected a scalar map result")
    info = Layout(boolean=ast.unparse(fn.returns) == "bool")
    for arg in fn.args.args:
        if not arg.annotation:
            reject(fn, "missing annotation")
        kind = ast.unparse(arg.annotation)
        if kind not in {
            "int",
            "str",
            "set[int]",
            "set[str]",
            "dict[str, int]",
            "dict[int, int]",
        }:
            reject(fn, "expected int or str keys and integer values")
        info.parameters[arg.arg] = kind
        if kind.startswith(("dict[", "set[")):
            info.maps[arg.arg] = kind
    if any("old_" + k in args for k in info.maps):
        reject(fn, "ambiguous map snapshot")
    roots = info.maps | {"old_" + k: t for k, t in info.maps.items()}
    literals = set()
    texts = set()

    def text(node):
        return (isinstance(node, ast.Constant) and type(node.value) is str) or (
            isinstance(node, ast.Name) and info.parameters.get(node.id) == "str"
        )

    def scalar(node, *, string=False):
        if text(node) != string:
            reject(node, "text keys support only membership and equality")
        match node:
            case ast.Constant(value=str() as s):
                tag = TEXT.encode(s, {})
                texts.add(tag)
                return tag
            case ast.Constant(value=v) if type(v) is int:
                literals.add(v)
                return v
            case ast.Name():
                return read(node)
            case ast.UnaryOp(op=ast.USub(), operand=x):
                return ir.Arithmetic(0, ast.Sub, scalar(x))
            case ast.BinOp(left=a, op=op, right=b) if isinstance(
                op, (ast.Add, ast.Sub)
            ):
                return ir.Arithmetic(scalar(a), type(op), scalar(b))
            case ast.Subscript(value=ast.Name() as d, slice=k) if roots.get(
                d.id, ""
            ).startswith("dict"):
                return ir.Arithmetic(read(d), Lookup, key(d, k))
            case ast.Call(
                func=ast.Attribute(value=ast.Name() as d, attr="get"),
                args=[k, v],
                keywords=[],
            ) if roots.get(d.id, "").startswith("dict"):
                return ir.Arithmetic(
                    ir.Arithmetic(read(d), Lookup, key(d, k)), Default, scalar(v)
                )
            case _:
                reject(node, "unsupported map expression")

    def key(container, node):
        return scalar(node, string="[str" in roots[container.id])

    def claims(node):
        match node:
            case ast.BoolOp(op=ast.And(), values=tests):
                return tuple(c for test in tests for c in claims(test))
            case ast.Compare(left=left, ops=ops, comparators=rights):
                result = []
                for op, right in zip(ops, rights, strict=True):
                    if (
                        isinstance(op, (ast.In, ast.NotIn))
                        and isinstance(right, ast.Name)
                        and right.id in roots
                    ):
                        result.append(
                            ir.Compare(
                                ir.Arithmetic(read(right), Contains, key(right, left)),
                                ast.Eq,
                                int(isinstance(op, ast.In)),
                            )
                        )
                    elif isinstance(op, (ast.Eq, ast.NotEq)) and text(left):
                        result.append(
                            ir.Compare(
                                scalar(left, string=True),
                                type(op),
                                scalar(right, string=True),
                            )
                        )
                    elif type(op) in CMP:
                        result.append(ir.Compare(scalar(left), type(op), scalar(right)))
                    else:
                        reject(node, "unsupported comparison")
                    left = right
                return tuple(result)
            case _:
                reject(node, "expected a comparison")

    pre, post = [], []
    verified = False
    for d in fn.decorator_list:
        match d:
            case ast.Name(id="verified") if (
                d is fn.decorator_list[0] and "verified" in imported
            ):
                verified = True
            case ast.Call(
                func=ast.Name(id="requires" | "ensures" as name),
                args=[ast.Lambda() as p],
                keywords=[],
            ) if name in imported:
                params = frozenset(parameters(p.args, p))
                allowed = set(args)
                if name == "ensures":
                    allowed.update(["result", *roots])
                if not params <= allowed or any(
                    isinstance(v, ast.Name) and v.id not in params
                    for v in ast.walk(p.body)
                ):
                    reject(p, "unknown map predicate argument")
                test = p.body
                exact = info.boolean and name == "ensures"
                if exact:
                    if (
                        not isinstance(test, ast.Compare)
                        or ast.unparse(test.left) != "result"
                        or len(test.ops) != 1
                        or not isinstance(test.ops[0], ast.Eq)
                    ):
                        reject(p, "expected result == (condition)")
                    test = test.comparators[0]
                    if len(claims(test)) != 1:
                        reject(test, "expected one boolean comparison")
                (pre if name == "requires" else post).append(
                    ir.Predicate(params, claims(test), False, p.lineno, exact=exact)
                )
            case _:
                reject(d, "expected checked map contract")
    if not post or (len(info.maps) > 1 and not verified):
        reject(fn, "expected @ensures and @verified for disjoint mutable arguments")

    def block(body):
        for stmt in body:
            line = stmt.lineno
            match stmt:
                case ast.Assign(
                    targets=[ast.Subscript(value=ast.Name() as d, slice=k)], value=v
                ) if info.maps.get(d.id, "").startswith("dict"):
                    yield ir.Store(read(d), key(d, k), scalar(v), line)
                case ast.Expr(
                    value=ast.Call(
                        func=ast.Attribute(
                            value=ast.Name() as s,
                            attr="add" | "discard" | "remove" as method,
                        ),
                        args=[k],
                        keywords=[],
                    )
                ) if info.maps.get(s.id, "").startswith("set"):
                    yield ir.Call(method, (read(s), key(s, k)), frozenset(), line)
                case ast.Assign(targets=[ast.Name(id=k)], value=v) if (
                    k not in roots and info.parameters.get(k) != "str"
                ):
                    yield ir.Assign(k, scalar(v), line)
                case ast.Pass():
                    continue
                case ast.If(test=test, body=yes, orelse=no):
                    parts = (
                        (ir.Compare(int(test.value), ast.Eq, 1),)
                        if isinstance(test, ast.Constant) and type(test.value) is bool
                        else claims(test)
                    )
                    if len(parts) != 1:
                        reject(stmt, "expected one map test")
                    yield ir.Branch(parts[0], tuple(block(yes)), tuple(block(no)))
                case ast.Return(value=ast.expr() as v) if info.boolean:
                    if isinstance(v, ast.Constant) and type(v.value) is bool:
                        yield ir.ReturnBool(v.value, line)
                    else:
                        yield ir.ReturnBool(ir.Junction(True, claims(v), line), line)
                case ast.Return(value=ast.expr() as v):
                    yield ir.Return(scalar(v), line)
                case _:
                    reject(stmt, "unsupported map statement")

    body = tuple(block(fn.body))
    info.map_literals = tuple(sorted(literals))
    info.text_literals = tuple(sorted(texts))
    return ir.Definition(
        fn.name,
        fn.lineno,
        fn.decorator_list[0].lineno,
        info,
        tuple(pre),
        tuple(post),
        body,
        frozenset(),
        direct_wp=True,
    )


CMP = {ast.Eq: eq, ast.NotEq: ne, ast.Gt: gt, ast.GtE: ge, ast.Lt: lt, ast.LtE: le}


def feasible(fn):
    """Exhibit a finite input. A failed bounded search never certifies a contract."""

    def value(x, env):
        match x:
            case int():
                return x
            case ir.Read(k):
                return env[k]
            case ir.Arithmetic(a, op, b) if op is Default:
                return value(a.left, env).get(value(a.right, env), value(b, env))
            case ir.Arithmetic(a, op, b):
                u, v = value(a, env), value(b, env)
                if op is Contains:
                    return int(v in u)
                if op is Lookup:
                    return u[v]
                return u + v if op is ast.Add else u - v
            case _:
                raise OutsideFragment

    ints = list(
        dict.fromkeys(
            [0, 1, 2, -1, *(x for n in fn.info.map_literals for x in (n, n + 1, n - 1))]
        )
    )
    keys = [k for k in fn.info.parameters if k not in fn.info.maps]
    domains = [
        ints
        if fn.info.parameters[k] == "int"
        else [0, TEXT.encode("a", {}), TEXT.encode("b", {}), *fn.info.text_literals]
        for k in keys
    ]

    def candidates():
        for row in product(*domains):
            states = []
            for kind in fn.info.maps.values():
                key_type = "str" if "[str" in kind else "int"
                literals = (
                    fn.info.text_literals if key_type == "str" else fn.info.map_literals
                )
                points = list(
                    dict.fromkeys(
                        [
                            *(
                                x
                                for k, x in zip(keys, row, strict=True)
                                if fn.info.parameters[k] == key_type
                            ),
                            *literals,
                        ]
                    )
                )
                states.append(
                    [set(), set(points), *({k} for k in points)]
                    if kind.startswith("set")
                    else [
                        {},
                        dict.fromkeys(points, 0),
                        dict.fromkeys(points, 1),
                        dict.fromkeys(points, 10),
                        dict(zip(points, range(len(points)), strict=True)),
                        dict(zip(points, reversed(range(len(points))), strict=True)),
                    ]
                )
            for state in product(*states):
                yield dict(zip(keys, row, strict=True)) | dict(
                    zip(fn.info.maps, state, strict=True)
                )

    for env in islice(candidates(), 20000):
        try:
            if all(
                CMP[c.op](value(c.left, env), value(c.right, env))
                for p in fn.requires
                for c in p.claims
            ):
                return True
        except KeyError:
            continue
    return False


def guard(kind, value):
    typ = set if kind.startswith("set") else dict
    key = str if "[str" in kind else int
    if (
        type(value) is not typ
        or any(type(k) is not key for k in value)
        or (type(value) is dict and any(type(v) is not int for v in value.values()))
    ):
        raise TypeError(f"expected exact {kind}")


TACTIC = "grind (linear)"


def declarations(fn, names, first):
    info = fn.info
    keys = list(info.maps)
    types = {
        k: "(ℤ → Bool)" if v.startswith("set") else "(ℤ → Option ℤ)"
        for k, v in info.maps.items()
    }
    env = {k: f"x{i}" for i, k in enumerate(info.parameters)}
    args = " ".join(env.values())
    sig = " ".join(f"({v} : {types.get(k, 'ℤ')})" for k, v in env.items())
    typ = conjunction(["ℤ", *types.values()])
    serial = count()

    def number(x, scope, checks):
        match x:
            case ir.Arithmetic(ir.Arithmetic(ir.Read(k), lookup, key), op, b) if (
                op is Default and lookup is Lookup
            ):
                at = f"({scope[k]} {number(key, scope, checks)})"
                return f"(cond (eqb ({names['present']} {at}) (of_nat 1)) ({names['value']} {at}) {number(b, scope, checks)})"
            case ir.Arithmetic(ir.Read(k), op, key) if op in (Contains, Lookup):
                at = f"({scope[k]} {number(key, scope, checks)})"
                if types[k.removeprefix("old_")].endswith("Bool)"):
                    return f"(cond {at} (of_nat 1) (of_nat 0))"
                present = f"({names['present']} {at})"
                if op is Contains:
                    return present
                checks.append(f"({present} ≡ (of_nat 1))")
                return f"({names['value']} {at})"
            case ir.Arithmetic(a, op, b):
                sign = "+" if op is ast.Add else "-"
                return f"({number(a, scope, checks)} {sign} {number(b, scope, checks)})"
            case _:
                return integer(x, scope)

    def claim(c, scope, checks, *, flag=False):
        a = number(c.left, scope, checks)
        b = number(c.right, scope, checks)
        op = c.op
        if (
            op is ast.LtE
            and isinstance(c.left, ir.Read)
            and c.left.name.removeprefix("old_") in types
        ):
            if flag:
                raise OutsideFragment
            return f"((k : ℤ) → {a} k ≡ true → {b} k ≡ true)"
        if op in (ast.Gt, ast.GtE):
            a, b = b, a
            op = ast.Lt if op is ast.Gt else ast.LtE
        if flag:
            test = {ast.Lt: "ltb", ast.LtE: "leb", ast.Eq: "eqb", ast.NotEq: "eqb"}[op]
            check = f"({test} {a} {b})"
            return f"(cond {check} false true)" if op is ast.NotEq else check
        sign = {ast.Lt: "<", ast.LtE: "≤", ast.Eq: "≡", ast.NotEq: "≢"}[op]
        return f"({a} {sign} {b})"

    pre = []
    for p in fn.requires:
        for c in p.claims:
            needs = []
            fact = claim(c, env, needs)
            if not set(needs) <= set(pre):
                raise ValueError("guard precondition lookups with membership first")
            pre.append(fact)
    final = (
        env
        | {"old_" + k: env[k] for k in keys}
        | {k: f"out.{i + 1}" for i, k in enumerate(keys)}
        | {"result": "out.0"}
    )
    post = []
    proofs = []
    for p in fn.ensures:
        for c in p.claims:
            needs = []
            fact = claim(c, final, needs)
            post.extend(needs)
            proofs.extend([TACTIC] * len(needs))
            if p.exact:
                post.extend(
                    [f"(out.0 ≡ of_nat 1 → {fact})", f"({fact} → out.0 ≡ of_nat 1)"]
                )
                proofs.extend([f"(λ yes. {TACTIC})", f"(λ yes. {TACTIC})"])
            else:
                post.append(fact)
                proofs.append(
                    f"(λ k member. {TACTIC})" if fact.startswith("((k : ℤ)") else TACTIC
                )

    def encode(body, scope):
        if not body:
            raise OutsideFragment
        step, *rest = body
        i = next(serial)
        checks = []

        def finish(n):
            return Program(
                f"(done {pair([n, *(scope[k] for k in keys)])})", pair(proofs)
            )

        match step:
            case ir.Assign(k, v):
                term = number(v, scope, checks)
                child = encode(rest, scope | {k: term})
            case ir.Store(ir.Read(k), x, _) | ir.Call(_, (ir.Read(k), x)):
                key = number(x, scope, checks)
                if isinstance(step, ir.Store):
                    update = f"(some {number(step.value, scope, checks)})"
                else:
                    if step.name == "remove":
                        checks.append(f"({scope[k]} {key} ≡ true)")
                    update = "true" if step.name == "add" else "false"
                updated = (
                    f"(λ (j{i} : ℤ). cond (eqb j{i} {key}) {update} ({scope[k]} j{i}))"
                )
                child = encode(rest, scope | {k: updated})
            case ir.Branch(ir.Compare() as c, yes, no):
                cond = claim(c, scope, checks, flag=True)
                yes_prog = encode([*yes, *rest], scope)
                no_prog = encode([*no, *rest], scope)
                child = Program(
                    f"(branch {cond} {yes_prog.term} {no_prog.term})",
                    f"((λ y{i}. {yes_prog.proof}), (λ n{i}. {no_prog.proof}))",
                )
            case ir.Return(value):
                child = finish(number(value, scope, checks))
            case ir.ReturnBool(test):
                flag = "false" if test is False else "true"
                if isinstance(test, ir.Junction):
                    for c in reversed(test.parts):
                        flag = (
                            f"(cond {claim(c, scope, checks, flag=True)} {flag} false)"
                        )
                child = finish(f"(cond {flag} (of_nat 1) (of_nat 0))")
            case _:
                raise OutsideFragment
        if checks:
            return Program(
                f"(check {conjunction(checks)} {child.term})",
                f"({evidence(len(checks), TACTIC)}, (λ checked{i}. {child.proof}))",
            )
        return child

    prog = encode(fn.body, env)
    label, prop, theorem = [f"goal{first + i}" for i in range(3)]
    hypotheses = "".join(f"{p} → " for p in pre)
    hints = " ".join(f"h{i}" for i in range(len(pre)))
    return [
        f"""-- Finite map WP for {fn.name}
abbrev {label} : {sig} → {names["code"]} {typ}
{label} {args} = {prog.term}""",
        f"""abbrev {prop} : {sig} → {typ} → Type 0
{prop} {args} out = {conjunction(post)}""",
        f"""{theorem} : {sig} → {hypotheses}{prop} {args} ({names["run"]} ({label} {args}))
{theorem} {args} {hints} =
  {names["sound"]} ({label} {args}) ({prop} {args}) ({prog.proof})""",
    ]
