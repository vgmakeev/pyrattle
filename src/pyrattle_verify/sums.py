"""Two-record sums. Specialize Python narrowing and eliminate both tags in AnTT."""

import ast
from copy import deepcopy
from dataclasses import dataclass
from itertools import count
from typing import override

from . import python_ir as ir
from .certificates import OutsideFragment, assertion, conjunction, integer, pair
from .expressions import comparisons, decision, scalar
from .records import key, unpack
from .scalar_wp import Program, branch, evidence, project
from .schemas import Layout, Project, reject


def alternatives(expr):
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.BitOr):
        return key(expr.left), key(expr.right)
    return "", ""


def discover(tree, shapes):
    aliases = {}
    functions = {}
    names = {
        s.name for s in tree.body if isinstance(s, (ast.FunctionDef, ast.ClassDef))
    }
    names.update(
        a.name for s in tree.body if isinstance(s, ast.ImportFrom) for a in s.names
    )
    for node in tree.body[:]:
        if (
            isinstance(node, ast.Assign)
            and len(node.targets) == 1
            and isinstance(node.targets[0], ast.Name)
        ):
            a, b = alternatives(node.value)
            name = node.targets[0].id
            if (
                a in shapes
                and b in shapes
                and name not in names
                and name not in aliases
            ):
                aliases[name] = (a, b)
                tree.body.remove(node)
        if not isinstance(node, ast.FunctionDef):
            continue
        for arg, ann in [
            ("result", node.returns),
            *((x.arg, x.annotation) for x in node.args.args),
        ]:
            a, b = aliases.get(key(ann), alternatives(ann))
            if a in shapes and b in shapes:
                if a == b or node.name in functions:
                    reject(node, "expected a single disjoint two-record sum")
                functions[node.name] = (arg, (a, b))
    return functions


@dataclass
class Plan:
    owner: str
    kinds: tuple[str, str]
    fields: dict[str, list[str]]
    cases: dict[str, ir.Scalar | None]
    claims: dict[str, list[ir.Compare]]
    guards: dict[str, list[ir.Compare]]


class Narrow(ast.NodeTransformer):
    def __init__(self, owner, kind, kinds, model):
        self.owner, self.kind, self.kinds, self.model = owner, kind, kinds, model
        self.bindings = {}

    @override
    def visit_Attribute(self, node):
        if key(node.value) != self.owner or node.attr not in self.model:
            reject(node, "unknown variant field")
        return ast.copy_location(
            ast.Name(self.owner + "." + node.attr, ast.Load()), node
        )

    @override
    def visit_Name(self, node):
        if node.id in self.bindings:
            return ast.copy_location(ast.Name(self.bindings[node.id], ast.Load()), node)
        return node

    def tag(self, node):
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            result = self.tag(node.operand)
            return None if result is None else not result
        if (
            isinstance(node, ast.Call)
            and key(node.func) == "isinstance"
            and not node.keywords
            and len(node.args) == 2
            and key(node.args[0]) == self.owner
            and key(node.args[1]) in self.kinds
        ):
            return key(node.args[1]) == self.kind
        return None

    def facts(self, node):
        if (
            isinstance(node, ast.BoolOp)
            and isinstance(node.op, ast.Or)
            and len(node.values) == 2
        ):
            match = self.tag(node.values[0])
            if match is not None:
                return () if match else self.facts(node.values[1])
        if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
            return tuple(c for x in node.values for c in self.facts(x))
        match = self.tag(node)
        if match is not None:
            return (ir.Compare(int(match), ast.Eq, 1),)
        if (
            isinstance(node, ast.Compare)
            and len(node.ops) == 1
            and isinstance(node.ops[0], ast.Eq)
            and (match := self.tag(node.left)) is not None
        ):
            (c,) = comparisons(self.visit(deepcopy(node.comparators[0])))
            inverse: dict[type[ast.cmpop], type[ast.cmpop]] = {
                ast.Eq: ast.NotEq,
                ast.NotEq: ast.Eq,
                ast.Lt: ast.GtE,
                ast.GtE: ast.Lt,
                ast.LtE: ast.Gt,
                ast.Gt: ast.LtE,
            }
            return (c if match else ir.Compare(c.left, inverse[c.op], c.right),)
        return comparisons(self.visit(deepcopy(node)))

    def select(self, stmt):
        for arm in stmt.cases:
            p = arm.pattern
            if arm.guard:
                reject(stmt, "unsupported pattern guard")
            if isinstance(p, ast.MatchAs) and p.name is None and p.pattern is None:
                return arm.body
            if not isinstance(p, ast.MatchClass) or key(p.cls) not in self.kinds:
                reject(stmt, "expected a record class pattern")
            if key(p.cls) != self.kind:
                continue
            slots = [*list(self.model)[: len(p.patterns)], *p.kwd_attrs]
            if len(set(slots)) != len(slots) or not set(slots) <= self.model.keys():
                reject(stmt, "invalid pattern fields")
            for field, pat in zip(slots, [*p.patterns, *p.kwd_patterns], strict=True):
                if (
                    not isinstance(pat, ast.MatchAs)
                    or pat.pattern
                    or pat.name == self.owner
                ):
                    reject(stmt, "expected simple capture")
                if pat.name:
                    self.bindings[pat.name] = self.owner + "." + field
            return arm.body
        return []


def lower(fn, imported, models, shapes, union) -> ir.Definition:
    from .frontend import model_guards, parameters

    owner, kinds = union
    args = parameters(fn.args, fn)
    if (
        not args
        or "result" in args
        or fn.type_params
        or owner != "result"
        and key(fn.returns) != "int"
    ):
        reject(fn, "expected an integer consumer or a sum producer")
    info = Layout()
    for arg in fn.args.args:
        if arg.arg != owner and key(arg.annotation) != "int":
            reject(fn, "expected integer parameters alongside a sum")
        info.parameters[arg.arg] = "sum" if arg.arg == owner else "int"
    plan = Plan(owner, kinds, {}, {}, {}, {})
    info.union = plan
    pre = []
    posts = []
    for d in fn.decorator_list:
        match d:
            case ast.Name(id="verified") if (
                d is fn.decorator_list[0] and "verified" in imported
            ):
                continue
            case ast.Call(
                func=ast.Name(id="requires" | "ensures" as op),
                args=[ast.Lambda() as p],
                keywords=[],
            ) if op in imported:
                names = frozenset(parameters(p.args, p))
                if not names <= set(args) | (
                    {"result"} if op == "ensures" else set()
                ) or any(
                    isinstance(n, ast.Name)
                    and n.id not in names | set(kinds) | {"isinstance"}
                    for n in ast.walk(p.body)
                ):
                    reject(p, "invalid sum predicate parameter")
                if op == "requires":
                    if owner in names:
                        reject(p, "put variant invariants on the record")
                    pre.append(
                        ir.Predicate(names, comparisons(p.body), False, p.lineno)
                    )
                else:
                    posts.append(p.body)
            case _:
                reject(d, "expected a sum contract")
    if not posts:
        reject(fn, "missing sum postcondition")
    for kind in kinds:
        model = models[kind]
        if any(c.kind != "int" or c.choices for c in model.values()) or any(
            shapes[kind].children.values()
        ):
            reject(fn, "expected flat integer fields in sum arms")
        plan.fields[kind] = list(model)
        local = Layout()
        local.record(owner, kind, models)
        plan.guards[kind] = [
            c for k, col in local.columns.items() for c in col.claims(k, fn.lineno)
        ]
        plan.guards[kind].extend(model_guards(model, owner, Project(local)))
        narrow = Narrow(owner, kind, kinds, model)
        plan.claims[kind] = [c for p in posts for c in narrow.facts(p)]
        if owner == "result":
            plan.claims[kind][:0] = plan.guards[kind]
            continue
        body = fn.body
        if (
            isinstance(body[0], ast.If)
            and (tag := narrow.tag(body[0].test)) is not None
        ):
            body = [*(body[0].body if tag else body[0].orelse), *body[1:]]
        elif isinstance(body[0], ast.Match) and key(body[0].subject) == owner:
            body = [*narrow.select(body[0]), *body[1:]]
        else:
            reject(fn, "narrow the sum with isinstance or match")
        if not body:
            plan.cases[kind] = None
        elif isinstance(body[0], ast.Return) and body[0].value:
            plan.cases[kind] = scalar(narrow.visit(deepcopy(body[0].value)))
        else:
            reject(fn, "expected return in each sum arm")

    def build(body):
        for s in body:
            match s:
                case ast.If(test=test, body=yes, orelse=no):
                    yield ir.Branch(decision(test), tuple(build(yes)), tuple(build(no)))
                case ast.Return(value=ast.Call(func=ast.Name(id=k)) as call) if (
                    k in kinds
                ):
                    vals = unpack(call, shapes[k])
                    yield ir.Construct(
                        k, tuple(scalar(vals[x]) for x in plan.fields[k]), s.lineno
                    )
                case _:
                    reject(s, "return a variant constructor")

    from .schemas import Column

    info.columns = {k: Column() for k in args if k != owner}
    return ir.Definition(
        fn.name,
        fn.lineno,
        fn.decorator_list[0].lineno,
        info,
        tuple(pre),
        (),
        tuple(build(fn.body)) if owner == "result" else (),
        frozenset(),
        direct_wp=True,
    )


def declarations(fn, names, first):
    plan = fn.info.union
    owner = plan.owner
    output = owner == "result"
    sum_type = (
        "("
        + " ⊎ ".join(conjunction(["ℤ"] * len(plan.fields[k])) for k in plan.kinds)
        + ")"
    )
    env = {k: f"x{i}" for i, k in enumerate(fn.info.parameters)}
    sig = " ".join(f"({v} : {sum_type if k == owner else 'ℤ'})" for k, v in env.items())
    args = " ".join(env.values())
    label, prop, theorem = [f"goal{first + i}" for i in range(3)]
    pre = [assertion(c, env) for p in fn.requires for c in p.claims]
    typ = sum_type if output else "ℤ"
    program = f"-- Record sum WP for {fn.name}\nabbrev {label} : {sig} → {names['code']} {typ}"
    predicate = f"abbrev {prop} : {sig} → {typ} → Type 0"
    premises = "".join(f"{c} → " for c in pre)
    binders = " ".join(f"h{i}" for i in range(len(pre)))
    guards = []
    serial = count()
    for side, kind in zip(("inl", "inr"), plan.kinds, strict=True):
        fields = [owner + "." + k for k in plan.fields[kind]]
        scope = (
            env
            | {"result": "out"}
            | dict(zip(fields, project("v", len(fields)), strict=True))
        )
        facts = [assertion(c, scope) for c in plan.claims[kind]]
        post = conjunction(facts) if facts else "(true ≡ true)"
        if output:
            predicate += f"\n{prop} {args} ({side} v) = {post}"
            continue
        params = " ".join(f"({side} v)" if k == owner else v for k, v in env.items())
        predicate += f"\n{prop} {params} out = {post}"
        checks = [assertion(c, scope) for c in plan.guards[kind]]
        guards.append((params, checks, evidence(len(facts))))
        term = plan.cases[kind]
        body = (
            "(check (false ≡ true) (done (of_nat 0)))"
            if term is None
            else f"(done {integer(term, scope)})"
        )
        program += f"\n{label} {params} = {body}"

    def encode(body):
        if not body:
            raise OutsideFragment
        step, *rest = body
        match step:
            case ir.Branch(test, yes, no):
                return branch(
                    test, encode([*yes, *rest]), encode([*no, *rest]), env, serial
                )
            case ir.Construct(k, values):
                side = "inl" if k == plan.kinds[0] else "inr"
                return Program(
                    f"(done ({side} {pair([integer(x, env) for x in values])}))",
                    evidence(len(plan.claims[k])),
                )
            case _:
                raise OutsideFragment

    if output:
        p = encode(fn.body)
        program += f"\n{label} {args} = {p.term}"
        guards = [(args, [], p.proof)]
    blocks = []
    if not output and any(g for _, g, _ in guards):
        guard = theorem
        theorem = f"goal{first + 3}"
        statement = f"abbrev {guard} : {sig} → Type 0"
        for params, checks, _ in guards:
            statement += f"\n{guard} {params} = {conjunction(checks) if checks else '(true ≡ true)'}"
        blocks.append(statement)
        premises += f"{guard} {args} → "
        binders += " valid"
    statement = (
        f"{theorem} : {sig} → {premises}{prop} {args} ({names['run']} ({label} {args}))"
    )
    for params, _, proof in guards:
        statement += f"\n{theorem} {params} {binders} = {names['sound']} ({label} {params}) ({prop} {params}) ({proof})"
    return [program, predicate, *blocks, statement]
