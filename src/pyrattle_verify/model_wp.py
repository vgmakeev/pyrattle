"""Read-only model inputs and checked constructors in the common WP language."""

import ast
from dataclasses import dataclass
from itertools import count, product

from . import python_ir as ir
from .certificates import (
    ListTerm,
    OutsideFragment,
    assertion,
    conjunction,
    integer,
    pair,
)
from .heap_wp import access, bind
from .protocol_wp import Nullable, Port
from .scalar_wp import Program, branch, evidence, project

_TYPES = {"int": "ℤ", "list[int]": "List ℤ", "int | None": "Option ℤ"}
_TACTIC = "omega (linear, lengths, division)"


@dataclass(frozen=True)
class OptionalTerm:
    value: str


def field(kind, name):
    if kind == "list[int]":
        return ListTerm(name)
    if kind == "int | None":
        return OptionalTerm(name)
    return name


def component(kind, expr, env):
    if isinstance(expr, ir.Read):
        source = env.get(expr.name)
        if kind == "list[int]" and isinstance(source, ListTerm):
            return source.value
        if kind == "int | None" and isinstance(source, OptionalTerm):
            return source.value
    if kind == "int | None":
        return "none" if expr is None else f"(some {integer(expr, env)})"
    if kind != "int" or expr is None:
        raise OutsideFragment
    return integer(expr, env)


def declarations(fn, names, first, targets):
    info = fn.info
    fields = info.result_fields
    port = Port(info, names) if info.ports else None
    # The admission witness stores a presence bit. AnTT represents it in Option.
    presence = {f"{k}.present" for k, v in info.parameters.items() if v == "int | None"}
    inputs = [(k, c) for k, c in info.columns.items() if k not in presence]
    params = [f"x{i}" for i in range(len(inputs))]
    scope = {k: field(col.kind, x) for (k, col), x in zip(inputs, params, strict=True)}
    pre = [
        assertion(claim, scope)
        for k, col in inputs
        for claim in col.claims(k, fn.lineno)
    ]
    pre.extend(assertion(c, scope) for p in fn.requires for c in p.claims)
    from .heap_wp import universal

    lists = {k: v.value for k, v in scope.items() if isinstance(v, ListTerm)}
    for p in fn.requires:
        for q in p.universals:
            pre.append(universal(q, scope, lists, names, pre))
    result = "ℤ"
    out = {"result": "out"}
    if fields:
        result = conjunction([_TYPES[c.kind] for c in fields.values()])
        out = {
            "result." + k: field(col.kind, x)
            for (k, col), x in zip(
                fields.items(), project("out", len(fields)), strict=True
            )
        }
    inner_result = result
    if port:
        inner_result = conjunction([result, *["ℤ"] * len(port.fields)])
        result = f"(Option {inner_result})"
        out = {k: v.replace("out", "out.0") for k, v in out.items()}
        out.update({"old_" + k: scope[k] for k in port.fields})
        out.update({k: f"out.{i + 1}" for i, k in enumerate(port.fields)})
    tactic = "grind (linear, division)" if port else _TACTIC
    post = [assertion(c, scope | out) for c in fn.result_checks]
    post.extend(assertion(c, scope | out) for p in fn.ensures for c in p.claims)
    leaf = evidence(len(post), tactic)

    def encode(block, env, serial, active):
        if not block:
            raise OutsideFragment
        step, *rest = block
        i = next(serial)
        var = f"v{i}"

        def visit(body=rest, local=env):
            return encode(body, local, serial, active)

        if port and (
            checked := port.require_values(
                step, env, i, lambda scope: visit(block, scope)
            )
        ):
            return checked

        def finish(value):
            return f"(done {port.finish(value, env) if port else value})"

        match step:
            case (
                ir.Assign(value=ir.Call() as call)
                | ir.Return(ir.Call() as call)
                | (ir.Call() as call)
            ):
                if port and call.name in port.methods:
                    return port.invoke(
                        step, call, env, i, lambda scope: visit(local=scope)
                    )
                from .wp_calls import Direct, application

                target = targets.get(call.name)

                def resume(value, _):
                    local = env
                    if isinstance(target, Direct) and target.fn.info.ports:
                        if not port or not isinstance(step, ir.Assign):
                            raise OutsideFragment
                        returned, *updates = project(value, 1 + len(port.fields))
                        local = env | dict(zip(port.fields, updates, strict=True))
                        value = returned
                    if isinstance(target, Direct) and target.result == "Bool":
                        value = f"(cond {value} (of_nat 1) (of_nat 0))"
                    if isinstance(step, ir.Return):
                        return Program(finish(value), leaf)
                    if not isinstance(step, ir.Assign):
                        return visit()
                    if isinstance(target, Direct) and (
                        columns := target.fn.info.result_fields
                    ):
                        outputs = {
                            f"{step.name}.{k}": field(c.kind, x)
                            for (k, c), x in zip(
                                columns.items(),
                                project(value, len(columns)),
                                strict=True,
                            )
                        }
                    else:
                        outputs = {step.name: value}
                    return visit(local=local | outputs)

                return application(
                    call,
                    targets,
                    names,
                    env,
                    {},
                    "(λ j. [])",
                    var,
                    resume,
                    port,
                )
            case ir.Branch(
                ir.Compare(ir.Presence(owner, None), ast.Eq, marker), yes, no
            ) if port:
                opt = env.get(owner.name)
                if not isinstance(opt, Nullable):
                    raise OutsideFragment
                return port.optional(
                    opt,
                    owner.name,
                    marker,
                    yes,
                    no,
                    env,
                    i,
                    lambda arm, scope: visit([*arm, *rest], scope),
                )
            case ir.Loop() if (
                not port
                and not fields
                and len(rest) == 1
                and isinstance(rest[0], ir.Return)
            ):
                from .scalar_wp import loop_program

                return loop_program(
                    step, env, names, None, lambda s: integer(rest[0].value, s), leaf
                )
            case ir.Assert(claims):
                child = visit()
                checks = [assertion(c, env) for c in claims]
                return Program(
                    f"(check {conjunction(checks)} {child.term})",
                    f"({evidence(len(checks), tactic)}, (λ checked{i}. {child.proof}))",
                )
            case ir.Construct(model, values) if model == info.result_model:
                parts = [
                    component(col.kind, v, env)
                    for col, v in zip(fields.values(), values, strict=True)
                ]
                term = finish(pair(parts))
                if not fn.result_checks:
                    return Program(term, leaf)
                actual = {
                    "result." + k: field(col.kind, x)
                    for (k, col), x in zip(fields.items(), parts, strict=True)
                }
                checks = [assertion(c, actual) for c in fn.result_checks]
                return Program(
                    f"(check {conjunction(checks)} {term})",
                    f"({evidence(len(checks), tactic)}, (λ validated{i}. {leaf}))",
                )
            case ir.Branch(
                ir.Compare(ir.Presence(owner, None), ast.Eq, marker), yes, no
            ):
                opt = env.get(owner.name)
                if not isinstance(opt, OptionalTerm):
                    raise OutsideFragment
                empty, full = (yes, no) if marker == 0 else (no, yes)
                t = visit([*empty, *rest], env | {owner.name: OptionalTerm("none")})
                f = visit([*full, *rest], env | {owner.name: var})
                return Program(
                    f"(optional {opt.value} {t.term} (λ {var}. {f.term}))",
                    f.proof if owner.name in active else t.proof,
                )
            case ir.Branch(ir.Compare(int(tag), ast.Is, 0), yes, no):
                child = visit([*(no if tag else yes), *rest])
                unused = f"(check (false ≡ true) {finish('(of_nat 0)')})"
                normal, raised = (unused, child.term) if tag else (child.term, unused)
                event = f"(inr (of_nat {tag}))" if tag else "(inl (of_nat 0))"
                return Program(
                    f"({names['route']} {event} {normal} {raised})", child.proof
                )
            case ir.Branch(test, yes, no):
                return branch(
                    test, visit([*yes, *rest]), visit([*no, *rest]), env, serial
                )
            case ir.Assign(value=ir.Index(owner, default=None) as read) | ir.Return(
                ir.Index(owner, default=None) as read
            ):
                child = (
                    visit(local=env | {step.name: var})
                    if isinstance(step, ir.Assign)
                    else Program(f"(done {var})", leaf)
                )
                xs = env.get(owner.name)
                if not isinstance(xs, ListTerm):
                    raise OutsideFragment
                return access(
                    read,
                    env,
                    "0",
                    f"(λ j. {xs.value})",
                    var,
                    child,
                    i,
                    names,
                )
            case ir.Abort() if port:
                return Program("(done none)", "refl")
            case ir.Return(value) if not fields:
                return Program(finish(integer(value, env)), leaf)
            case ir.Assign(key, value):
                expr = integer(value, env)
                child = visit(local=env | {key: var})
                return Program(
                    f"(assign {expr} (λ {var}. {child.term}))",
                    bind(child.proof, var, "ℤ", expr),
                )
            case _:
                raise OutsideFragment

    sig = " ".join(
        f"({x} : {_TYPES[col.kind]})"
        for x, (_, col) in zip(params, inputs, strict=True)
    )
    args = " ".join(params)
    laws = ""
    if port:
        sig = " ".join(port.signature) + " " + sig
        args = " ".join(port.impls) + " " + args
        laws = "".join(f"{law} → " for _, law in port.laws)
    label, prop, theorem = (f"goal{first + i}" for i in range(3))
    from .wp_calls import Direct

    targets[fn.name] = Direct(
        fn, label, prop, theorem, pre, result, inner_result=inner_result
    )
    predicate = conjunction(post) if post else "(true ≡ true)"
    hypotheses = "".join(f"{c} → " for c in pre)
    binders = " ".join(f"h{i}" for i in range(len(pre)))
    if port:
        binders = " ".join(k for k, _ in port.laws) + " " + binders
        hypotheses = laws + hypotheses
    statement = f"""-- Model WP for {fn.name}
{theorem} : {sig} → {hypotheses}{prop} {args} ({names["run"]} ({label} {args}))"""
    variants = [
        ("none", f"(some z{i})") if col.kind == "int | None" else (params[i],)
        for i, (_, col) in enumerate(inputs)
    ]
    if sum(len(v) > 1 for v in variants) > 4:
        raise OutsideFragment
    program = encode(fn.body, scope, count(), set())
    for variant in product(*variants):
        active = {
            key
            for (key, _), arg in zip(inputs, variant, strict=True)
            if arg.startswith("(some ")
        }
        # Splitting an optional changes the proof branch, never the program.
        proof = (
            encode(fn.body, scope, count(), active).proof if active else program.proof
        )
        actual = " ".join([*(port.impls if port else ()), *variant])
        statement += f"""
{theorem} {actual} {binders} =
  {names["sound"]} ({label} {actual}) ({prop} {actual}) ({proof})"""
    prop_def = (
        f"""abbrev {prop} : {sig} → {result} → Type 0
{prop} {args} none = (true ≡ true)
{prop} {args} (some out) = {predicate}"""
        if port
        else f"""abbrev {prop} : {sig} → {result} → Type 0
{prop} {args} out = {predicate}"""
    )
    return [
        f"""-- Checked model program for {fn.name}
abbrev {label} : {sig} → {names["code"]} {result}
{label} {args} = {program.term}""",
        prop_def,
        statement,
    ]
