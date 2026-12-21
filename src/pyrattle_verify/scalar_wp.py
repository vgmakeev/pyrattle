"""AnTT semantics and weakest precondition for a pure residual integer IR.

Lowering supplies the program and the shape of a candidate proof. AnTT
computes the required proposition from the program and checks the universal
soundness theorem, independently of Python's symbolic execution paths.
"""

import ast
from dataclasses import dataclass

from . import python_ir as ir
from .certificates import (
    Fork,
    Leaf,
    OutsideFragment,
    assertion,
    conjunction,
    guard_names,
    integer,
    operands,
    pair,
)
from .loop_certificates import assignments, transitions, writes
from .wp_checker import rules


@dataclass(frozen=True)
class Program:
    term: str
    proof: str


def branch(test, yes: Program, no: Program, env, index) -> Program:
    match test:
        case bool():
            return yes if test else no
        case ir.Negate(inner):
            return branch(inner, no, yes, env, index)
        case ir.Junction(conjunction, parts):
            for part in reversed(parts):
                edge = branch(part, yes, no, env, index)
                if conjunction:
                    yes = edge
                else:
                    no = edge
            return yes if conjunction else no
        case ir.Compare():
            a, op, b = operands(test, env)
            if op is ast.NotEq:
                yes, no = no, yes
            fun = {ast.Lt: "ltb", ast.LtE: "leb", ast.Eq: "eqb", ast.NotEq: "eqb"}[op]
            i = next(index)
            return Program(
                f"(branch ({fun} {a} {b}) {yes.term} {no.term})",
                f"((λ t{i}. {yes.proof}), (λ f{i}. {no.proof}))",
            )
        case _:
            raise OutsideFragment


def project(name, size):
    return [name] if size == 1 else [f"{name}.{i}" for i in range(size)]


def evidence(size, tactic="omega linear"):
    return pair([tactic] * size) if size else "refl"


@dataclass(frozen=True)
class Callee:
    definition: ir.Definition
    program: str
    theorem: int


def invoke(call, env, result, child, target: Callee, run) -> Program:
    fn = target.definition
    if any(p.when for p in fn.ensures) or any(x is None for x in call.args):
        raise OutsideFragment
    args = [integer(x, env) for x in call.args]
    scope = dict(zip(fn.info.parameters, args, strict=True))
    pre = [assertion(c, scope) for p in fn.requires for c in p.claims]
    scope["result"] = result
    post = [assertion(c, scope) for p in fn.ensures for c in p.claims]
    actual = f"({run} ({target.program} {' '.join(args)}))"
    requires = conjunction(pre) if pre else "(true ≡ true)"
    applied = " ".join(args + project("req", len(pre)))
    proofs = pair([f"(goal{target.theorem + j} {applied})" for j in range(len(post))])
    return Program(
        f"(call ℤ {actual} {requires} (λ {result}. {conjunction(post)}) (λ {result}. {child.term}))",
        f"({evidence(len(pre))}, (λ req. {proofs}), (λ {result} facts{result}. {child.proof}))",
    )


def loop_program(
    loop, env, rules, define, finish, exit_proof="omega linear", binder="u"
) -> Program:
    """Quantify over the entire tuple of registers at an arbitrary loop head."""
    names = loop.writes
    if not names or set(names) != set(writes(loop.body)):
        raise OutsideFragment
    state = conjunction(["ℤ"] * len(names))
    initial = pair([env[n] for n in names])

    def registers(binder):
        return env | dict(zip(names, project(binder, len(names)), strict=True))

    def invariant(scope):
        return conjunction([assertion(c, scope) for c in loop.invariant])

    head = registers(binder)
    split = rules["split"]
    left, op, right = operands(loop.test, head)
    if op not in (ast.Lt, ast.LtE, ast.Eq):
        raise OutsideFragment
    compare = {ast.Lt: "ltb", ast.LtE: "leb", ast.Eq: "eqb"}[op]
    test = f"({compare} {left} {right})"
    rank = integer(loop.measure, head)
    entry = evidence(len(loop.invariant))
    after = registers("z")
    motive = f"(λ z. {invariant(after)} × ({integer(loop.measure, after)} < {rank}))"

    def keep(node, depth):
        if isinstance(node, Fork):
            return (
                f"{split} {state} {node.test} {node.yes.value} {node.no.value} {motive} "
                f"(λ t{depth}. {keep(node.yes, depth + 1)}) (λ f{depth}. {keep(node.no, depth + 1)})"
            )
        return f"({entry}, omega linear)"

    inner = [i for i, stmt in enumerate(loop.body) if isinstance(stmt, ir.Loop)]
    if inner:
        if len(inner) != 1 or binder != "u":
            raise OutsideFragment
        pos = inner[0]
        start = assignments(loop.body[:pos], head)

        def resume(scope):
            final = assignments(loop.body[pos + 1 :], scope)
            return pair([final[n] for n in names])

        # The outer step actually runs the inner program. Its continuation
        # proves preservation and strict progress of the enclosing loop.
        child = loop_program(
            loop.body[pos],
            start,
            rules,
            define,
            resume,
            f"({entry}, omega linear)",
            "inner",
        )
        args = " ".join(env.values())
        label = define(f"""-- WP inner loop
abbrev {{label}} : ({args} : ℤ) (u : {state}) → {rules["code"]} {state}
{{label}} {args} u = {child.term}""")
        step = f"({label} {args} u)"
        preserve = child.proof
    else:
        tree = transitions(
            loop.body, head, lambda after, _: Leaf(pair([after[n] for n in names]), ())
        )
        step = f"(done {tree.value})"
        preserve = keep(tree, 0)

    suffix = "" if binder == "u" else "Inner"
    return Program(
        f"(while {state} {initial} (λ {binder}. {test}) (λ {binder}. {step}) "
        f"(λ {binder}. {invariant(head)}) (λ {binder}. {rank}) (λ {binder}. (done {finish(head)})))",
        f"({entry}, (λ {binder} h{suffix}. omega linear), (λ {binder} h{suffix} active{suffix}. omega linear), "
        f"(λ {binder} h{suffix} active{suffix}. {preserve}), (λ {binder} h{suffix} stopped{suffix}. {exit_proof}))",
    )


def encode(body: ir.Block, env, index, targets, ruleset, define) -> Program:
    if not body:
        raise OutsideFragment
    step, *rest = body

    def visit(block, scope):
        return encode(tuple(block), scope, index, targets, ruleset, define)

    match step:
        case ir.Assign(name, (int() | ir.Read() | ir.Arithmetic()) as value):
            binder = f"a{next(index)}"
            child = visit(rest, env | {name: binder})
            literal = integer(value, env)
            return Program(
                f"(assign {literal} (λ {binder}. {child.term}))",
                f"let {binder} : ℤ = {literal} in {child.proof}",
            )
        case ir.Return((int() | ir.Read() | ir.Arithmetic()) as value):
            return Program(f"(done {integer(value, env)})", "omega linear")
        case ir.Branch(test, yes, no):
            return branch(
                test,
                visit(yes + tuple(rest), env),
                visit(no + tuple(rest), env),
                env,
                index,
            )
        case ir.Assign(value=ir.Call() as call) | ir.Return(ir.Call() as call):
            if not isinstance(targets.get(call.name), Callee):
                raise OutsideFragment
            binder = f"w{next(index)}"
            if isinstance(step, ir.Assign):
                child = visit(rest, env | {step.name: binder})
            else:
                child = Program(f"(done {binder})", "omega linear")
            return invoke(call, env, binder, child, targets[call.name], ruleset["run"])
        case ir.Assert(claims):
            child = visit(rest, env)
            tests = conjunction([assertion(c, env) for c in claims])
            return Program(
                f"(check {tests} {child.term})",
                f"({evidence(len(claims), 'first_of (grind_qf, omega linear)')}, (λ ok{next(index)}. {child.proof}))",
            )
        case ir.Loop() if len(rest) == 1 and isinstance(rest[0], ir.Return):
            result = rest[0].value
            if not isinstance(result, (int, ir.Read, ir.Arithmetic)):
                raise OutsideFragment
            return loop_program(
                step, env, ruleset, define, lambda scope: integer(result, scope)
            )
        case _:
            raise OutsideFragment


def append(
    declarations: list[str], functions, first: int, certified, *, shared_rules=None
) -> tuple[list[str], str]:
    from itertools import count

    from . import (
        aggregates,
        division_wp,
        functional,
        heap_wp,
        recursion_wp,
        sums,
        validation_wp,
    )
    from .wp_calls import fixed_frame
    from .wp_checker import DIV_IMPORTS, HEAP_IMPORTS

    checked: list[str] = []
    targets = {}
    validated = {}
    owners = {f.node.name: f for f in functions}
    frames = {f.node.name: f.frames for f in functions}

    def eligible(fn):
        if fn.info.maps or fn.info.union:
            return True
        if fn.ensures and fn.ensures[0].exists is not None:
            return True
        if fn.info.division or validation_wp.candidate(fn):
            return True
        if not fn.ensures or fn.info.boolean:
            return False
        return all(
            k == "int" for k in fn.info.parameters.values()
        ) or heap_wp.candidate(fn)

    candidates = [
        f.node
        for f in functions
        if (f.node.name in certified or f.node.direct_wp) and eligible(f.node)
    ]
    loops = any(isinstance(s, ir.Loop) for fn in candidates for s in fn.body)
    # Track how much of a variable-length list callers observe.
    callees: dict[str, int] = {}
    for caller in candidates:
        for name in caller.callees:
            callees[name] = max(callees.get(name, 0), caller.info.prefix)
    heap = any(
        fn.info.maps or fn.info.model_wp or heap_wp.candidate(fn) for fn in candidates
    )
    recursive = any(fn.rank is not None for fn in candidates)
    if shared_rules is None:
        blocks, ruleset = rules(
            first + len(declarations),
            loops,
            heap,
            recursive,
            division=any(fn.info.division for fn in candidates),
        )
    else:
        blocks, ruleset = [], shared_rules
    if any(fn.info.rows for fn in candidates):
        from .row_rules import helpers as row_helpers

        more, row_names = row_helpers(first + len(declarations) + len(blocks))
        ruleset = ruleset | row_names
        blocks.extend(more)
    for existential, needed in [
        (False, any(fn.info.summation for fn in candidates)),
        (True, any(p.exists is not None for fn in candidates for p in fn.ensures)),
    ]:
        if needed:
            more, ruleset = aggregates.helpers(
                first + len(declarations) + len(blocks),
                ruleset,
                existential=existential,
            )
            blocks.extend(more)
    code, run, sound = (ruleset[key] for key in ("code", "run", "sound"))
    if any(fn.info.routed for fn in candidates):
        route = f"goal{first + len(declarations) + len(blocks)}"
        ruleset = ruleset | {"route": route}
        blocks.append(f"""-- Dispatch a normal or exceptional continuation at the current state
abbrev {route} : {{R : Type 0}} → (ℤ ⊎ ℤ) → {code} R → {code} R → {code} R
{route} (inl a) normal raised = normal
{route} (inr e) normal raised = raised""")
    for fn in candidates:
        if fn.name in callees and not frames[fn.name]:
            frames[fn.name] = fixed_frame(fn, frames)
        offset = first + len(declarations) + (0 if checked else len(blocks))
        if (
            fn.info.maps
            or fn.info.union
            or fn.info.division
            or fn.rank is not None
            or validation_wp.candidate(fn)
            or heap_wp.candidate(fn)
        ):
            try:
                if fn.info.rows:
                    from .row_wp import declarations as row_declarations

                    extra = row_declarations(fn, ruleset, offset)
                elif fn.info.union:
                    extra = sums.declarations(fn, names=ruleset, first=offset)
                elif fn.info.maps:
                    extra = functional.declarations(fn, ruleset, offset)
                elif fn.ensures and fn.ensures[0].exists is not None:
                    extra = aggregates.declarations(fn, ruleset, offset, targets)
                elif fn.info.division:
                    extra = division_wp.declarations(fn, ruleset, offset, targets)
                elif fn.rank is not None:
                    extra = recursion_wp.declarations(fn, ruleset, offset, targets)
                elif validation_wp.candidate(fn):
                    extra = validation_wp.declarations(
                        fn, ruleset, offset, validated, targets
                    )
                else:
                    extra = heap_wp.declarations(
                        fn,
                        ruleset,
                        offset,
                        targets,
                        frames[fn.name] if fn.name in callees else (),
                        callees.get(fn.name, 0),
                    )
            except OutsideFragment:
                continue
            if not checked:
                declarations.extend(blocks)
            if fn.direct_wp and (source := fn.source_expression) is not None:
                from .source_expression import TranslationError

                if source.parameters != tuple(
                    fn.info.columns
                ) or source.fields != tuple(fn.info.result_fields):
                    raise TranslationError(f"{fn.name}: projected field order differs")
                args = " ".join(f"x{i}" for i in range(len(source.parameters)))
                equality = f"goal{offset + len(extra)}"
                extra.append(f"""-- Python return equality for {fn.name}
{equality} : ({args} : ℤ) → {run} (goal{offset} {args}) ≡ {source.value}
{equality} {args} = refl""")
            declarations.extend(extra)
            owners[fn.name].wp_start = offset
            checked.append(fn.name)
            continue
        source = fn.source_expression
        if (
            source is None
            and not fn.callees
            and not any(isinstance(s, ir.Loop) for s in fn.body)
        ):
            continue
        env = {name: f"x{i}" for i, name in enumerate(fn.info.parameters)}
        helpers = []

        def define(text, offset=offset, helpers=helpers):
            name = f"goal{offset + len(helpers)}"
            helpers.append(text.format(label=name))
            return name

        try:
            program = encode(fn.body, env, count(), targets, ruleset, define)
        except OutsideFragment:
            continue
        if not checked:
            declarations.extend(blocks)
        declarations.extend(helpers)
        owners[fn.name].wp_start = offset
        checked.append(fn.name)
        args = " ".join(env.values())
        term = program.term
        if fn.name in callees or source is None:
            label = f"goal{first + len(declarations)}"
            declarations.append(f"""-- WP program for {fn.name}
abbrev {label} : ({args} : ℤ) → {code} ℤ
{label} {args} = {term}""")
            term = f"({label} {args})"
            targets[fn.name] = Callee(fn, label, first + len(declarations))
        value = source.value if source else f"({run} {term})"
        agrees = f"let agrees : {run} program ≡ {value} = refl in\n  " if source else ""
        pre = [assertion(c, env) for p in fn.requires for c in p.claims]
        for post in fn.ensures:
            conditions = [*pre, *(assertion(c, env) for c in post.when)]
            premises = "".join(f"{c} → " for c in conditions)
            binders = " ".join(
                [args, *(f"p{i}" for i in range(len(pre))), *guard_names(post.when)]
            )
            for claim in post.claims:
                name = f"goal{first + len(declarations)}"
                motive = assertion(claim, env | {"result": "r"})
                conclusion = assertion(claim, env | {"result": value})
                declarations.append(f"""-- WP for {fn.name}
{name} : ({args} : ℤ) → {premises}{conclusion}
{name} {binders} =
  let program : {code} ℤ = {term} in
  {agrees}{sound} program (λ r. {motive}) ({program.proof})""")
    imports = HEAP_IMPORTS + "\n" if heap and checked else ""
    if any(fn.info.division or fn.info.model_wp for fn in candidates):
        imports += DIV_IMPORTS + "\n"
    return checked, imports
