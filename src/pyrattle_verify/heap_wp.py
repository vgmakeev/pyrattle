"""Lower list references and optional integers to the common AnTT program.

A reference is a heap address, never the current contents of its cell.
Continuation binders carry the updated heap through all subsequent statements.
"""

import ast
import re
from collections.abc import Callable
from dataclasses import replace
from itertools import count, product

from . import python_ir as ir
from .certificates import ListTerm, OutsideFragment, conjunction, integer, pair
from .heap_loop_wp import expand_reads, loop_program
from .primitives import SCALARS
from .primitives import render as primitive
from .scalar_wp import Program, branch, evidence
from .wp_calls import Layout, Summary, application, frame_contract

_BOUNDS = "omega (linear, lengths)"
_PROOF = (
    "first_of (grind_qf, omega (linear, lengths), grind (linear, lengths, elements))"
)


def candidate(fn: ir.Definition):
    kinds = list(fn.info.parameters.values())
    if "dict[str, int]" in kinds and not 1 <= len(fn.info.map_keys) <= 2:
        return False
    return (
        not any(p.guarded or p.skip_if is not None or p.when for p in fn.requires)
        and set(kinds) <= {"int", "list[int]", "int | None", "dict[str, int]"}
        and (fn.info.disjoint or kinds.count("list[int]") <= 1)
        and kinds.count("int | None") <= 1
        and kinds.count("dict[str, int]") * len(fn.info.map_keys) <= 4
        and (
            fn.info.refined
            or fn.info.composed
            or any(k != "int" for k in kinds)
            or any(
                isinstance(s, ir.Assign) and isinstance(s.value, ir.Allocate)
                for s in fn.body
            )
        )
    )


def bind(proof, var, typ, value):
    """WP reduces a continuation by substitution. Name values that a later
    callee theorem also needs as explicit arguments in the proof term.
    """
    if re.search(rf"\b{var}\b", proof):
        return f"let {var} : {typ} = {value} in {proof}"
    return proof


def updated(proof, names, new, heap, addr, xs):
    return bind(proof, new, names["heap"], f"({names['put']} {heap} {addr} {xs})")


def access(step, env, addr, heap, binder, child, serial, names) -> Program:
    def emit(back, magnitude) -> Program:
        sign = "true" if back else "false"
        args = f"{heap} {addr} {sign} {magnitude}"
        xs = f"({heap} {addr})"
        index = f"({names['index']} (length {xs}) {sign} {magnitude})"
        evidence = f"safe{serial}"
        if isinstance(step, ir.Pop):
            op = f"remove {args}"
            evidence = f"j{serial} normalized{serial} safe{serial}"
            var, new = binder.split()
            index = f"j{serial}"
            proof = updated(
                child.proof, names, new, heap, addr, f"({names['erase']} {xs} {index})"
            )
            proof = bind(proof, var, "ℤ", f"(get_or {xs} {index} (of_nat 0))")
        elif isinstance(step, ir.Store):
            value = integer(step.value, env)
            op = f"store {args} {value}"
            evidence += f" written{serial} frame{serial}"
            proof = updated(
                child.proof, names, binder, heap, addr, f"(set {xs} {index} {value})"
            )
        else:
            op = f"load {args}"
            proof = bind(child.proof, binder, "ℤ", f"(get_or {xs} {index} (of_nat 0))")
        tactic = (
            _BOUNDS
            if isinstance(step.index, (int, str))
            else "grind (linear, lengths, one_part)"
        )
        bounds = pair([tactic, tactic]) if back else tactic
        return Program(
            f"({op} (λ {binder}. {child.term}))",
            f"({bounds}, (λ {evidence}. {proof}))",
        )

    key = step.index
    if isinstance(key, str):
        return emit(False, "0")
    if type(key) is int:
        return emit(key < 0, str(abs(key)))
    if not isinstance(key, (ir.Read, ir.Arithmetic)):
        raise OutsideFragment
    value = integer(key, env)
    yes, no = emit(True, f"(down {value})"), emit(False, f"(up {value})")
    return Program(
        f"(branch (ltb {value} (of_nat 0)) {yes.term} {no.term})",
        f"((λ neg{serial}. {yes.proof}), (λ pos{serial}. {no.proof}))",
    )


def encode(
    body,
    env,
    refs,
    heap,
    serial,
    layout,
    targets,
    leaves,
    stores=(),
    on_end: Callable[..., Program] | None = None,
) -> Program:
    if not body:
        if on_end is not None:
            return on_end(env, heap)
        raise OutsideFragment
    names = layout.names
    option = next(
        (k for k, v in layout.fn.info.parameters.items() if v == "int | None"), None
    )
    # Resolve length expressions against this version, including in guards.
    # A tracked dictionary key conveys no information about unrelated keys.
    env = env | {
        (name[0] if isinstance(name, tuple) else name): None
        if isinstance(name, tuple)
        else ListTerm(f"({heap} {addr})")
        for name, addr in refs.items()
    }
    step, *rest = body
    i = next(serial)
    var, new = f"v{i}", f"s{i}"

    def visit(
        block=rest, scope=env, addresses=refs, state=heap, writes=stores
    ) -> Program:
        child = encode(
            block,
            scope,
            addresses,
            state,
            serial,
            layout,
            targets,
            leaves,
            writes,
            on_end,
        )
        if len(child.term) + len(child.proof) > 131072:
            raise OutsideFragment
        return child

    def finish(x, state=heap) -> Program:
        if on_end is not None:
            raise OutsideFragment
        # For arithmetic on several writes, expose the read-back and frame
        # equations before asking omega to combine the resulting integers.
        tactic = _PROOF
        if len(stores) > 1:
            keys = sorted({k for _, k in stores})
            facts = []
            for number, key in reversed(stores):
                facts.append(f"written{number}")
                facts.extend(f"frame{number} {k} (omega)" for k in keys if k != key)
            tactic = f"simp ({', '.join(facts)}) (omega linear)"
        label = leaves.setdefault(tactic, f"end{len(leaves)}")
        return Program(f"(done ({x}, {state}))", "{" + label + "}")

    def ref(owner, key=None):
        name = (owner.name, key) if isinstance(key, str) else owner.name
        if name not in refs:
            raise OutsideFragment
        return refs[name]

    if expanded := expand_reads(step, i):
        return visit([*expanded, *rest])
    match step:
        case ir.Assert(claims):
            snapshots = {k: f"({heap} {a})" for k, a in refs.items()}
            bounds = []
            facts = [contract(c, env, snapshots, option, names, bounds) for c in claims]
            checks = [*dict.fromkeys(bounds), *facts]
            child = visit()
            return Program(
                f"(check {conjunction(checks)} {child.term})",
                f"({evidence(len(checks), _PROOF)}, (λ ok{i}. {child.proof}))",
            )
        case ir.Loop():

            def iteration(scope, state, finish_step):
                return encode(
                    step.body,
                    scope,
                    refs,
                    state,
                    serial,
                    layout,
                    targets,
                    leaves,
                    on_end=finish_step,
                )

            return loop_program(step, env, refs, heap, layout, i, iteration, visit)
        case ir.Assign(name, ir.Allocate(items)):
            addr = str(i + max(1, len(layout.cells)))
            xs = "[]"
            for item in reversed(items):
                xs = f"({integer(item, env)} ∷ {xs})"
            child = visit(addresses=refs | {name: addr}, state=new)
            return Program(
                f"(alloc {heap} {addr} {xs} (λ {new}. {child.term}))",
                updated(child.proof, names, new, heap, addr, xs),
            )
        case ir.Assign(name, ir.Read(owner)) if owner in refs:
            child = visit(addresses=refs | {name: var})
            proof = bind(child.proof, var, "ℕ", refs[owner])
            return Program(f"(alias {refs[owner]} (λ {var}. {child.term}))", proof)
        case ir.Assign(
            name,
            (int() | ir.Read() | ir.Arithmetic() | ir.Length() | ir.Sum()) as value,
        ):
            literal = integer(value, env)
            child = visit(scope=env | {name: var})
            return Program(
                f"(assign {literal} (λ {var}. {child.term}))",
                bind(child.proof, var, "ℤ", literal),
            )
        case (
            ir.Assign(value=ir.Call() as call)
            | ir.Return(ir.Call() as call)
            | (ir.Call() as call)
        ):
            target = targets.get(call.name)
            if (
                isinstance(target, Summary)
                and target.layout.fn.info.output.kind == "list[int]"
                and isinstance(step, ir.Assign)
            ):
                raise OutsideFragment("returned list identity requires a direct return")

            def resume(result, state):
                if isinstance(step, ir.Return):
                    return finish(result, state)
                scope = (
                    env | {step.name: result} if isinstance(step, ir.Assign) else env
                )
                return visit(scope=scope, state=state)

            return application(
                call, targets, layout.names, env, refs, heap, var, resume
            )
        # One tracked literal dictionary key is an empty or singleton cell.
        case ir.Assign(name, ir.Index(owner, str(key), _, default)) if (
            default is not None
        ):
            child = visit(scope=env | {name: var})
            get = f"(get_elem? ({heap} {ref(owner, key)}) 0)"
            if re.search(rf"\b{var}\b", child.proof):
                raise OutsideFragment
            fallback = f"(assign {integer(default, env)} (λ {var}. {child.term}))"
            return Program(
                f"(optional {get} {fallback} (λ {var}. {child.term}))", child.proof
            )
        case ir.Store(owner, str(key), value, augmented=None):
            child = visit(state=new)
            addr = ref(owner, key)
            xs = f"({integer(value, env)} ∷ [])"
            return Program(
                f"(alloc {heap} {addr} {xs} (λ {new}. {child.term}))",
                updated(child.proof, names, new, heap, addr, xs),
            )
        case ir.Store(owner, None, value, augmented=None):
            child = visit(state=new)
            addr = ref(owner)
            x = integer(value, env)
            proof = child.proof
            if layout.fn.info.summation:
                total = names["sum"]
                seq = f"({heap} {addr})"
                law = f"{total} ({seq} ++ ({x} ∷ [])) ≡ {total} {seq} + {x}"
                proof = (
                    f"let added{i} : {law} = {names['sum_push']} {seq} {x} in {proof}"
                )
            return Program(
                f"(push {heap} {addr} {x} (λ {new}. {child.term}))",
                updated(
                    proof,
                    names,
                    new,
                    heap,
                    addr,
                    f"(({heap} {addr}) ++ ({x} ∷ []))",
                ),
            )
        case ir.Store(owner, augmented=None):
            writes = stores
            if type(step.index) is int and step.index >= 0:
                writes = (*stores, (i, step.index))
            return access(
                step,
                env,
                ref(owner),
                heap,
                new,
                visit(state=new, writes=writes),
                i,
                names,
            )
        case ir.Pop(owner, target, _, -1):
            child = visit(scope=env | {target: var} if target else env, state=new)
            addr = ref(owner)
            xs = f"({heap} {addr})"
            idx = f"(length {xs} -ₙ 1)"
            proof = updated(child.proof, names, new, heap, addr, f"(take {idx} {xs})")
            proof = bind(proof, var, "ℤ", f"(get_or {xs} {idx} (of_nat 0))")
            return Program(
                f"(pop {heap} {addr} (λ {var} {new}. {child.term}))",
                f"({_BOUNDS}, (λ safe{i}. {proof}))",
            )
        case ir.Pop(owner, target):
            child = visit(scope=env | {target: var} if target else env, state=new)
            return access(step, env, ref(owner), heap, f"{var} {new}", child, i, names)
        case ir.Assign(value=ir.Index(owner, default=None) as item) | ir.Return(
            ir.Index(owner, default=None) as item
        ):
            child = (
                visit(scope=env | {step.name: var})
                if isinstance(step, ir.Assign)
                else finish(var)
            )
            return access(item, env, ref(owner, item.index), heap, var, child, i, names)
        case ir.Return(ir.Read() as owner) if layout.fn.info.output.kind == "list[int]":
            return finish(f"({heap} {ref(owner)})")
        case ir.Return(
            (int() | ir.Read() | ir.Arithmetic() | ir.Length() | ir.Sum()) as value
        ):
            return finish(integer(value, env))
        case ir.Branch(
            ir.Compare(ir.Presence(owner, None), ast.Eq, marker), yes, no
        ) if option == owner.name:
            empty, full = (yes, no) if marker == 0 else (no, yes)
            t = visit([*empty, *rest])
            f = visit([*full, *rest], env | {option: var})
            if t.proof != f.proof:
                raise OutsideFragment
            return Program(
                f"(optional {env[option]} {t.term} (λ {var}. {f.term}))", t.proof
            )
        case ir.Branch(test, yes, no):
            return branch(test, visit([*yes, *rest]), visit([*no, *rest]), env, serial)
        case _:
            raise OutsideFragment


def renderer(env, snapshots, option, names, bounds):
    def render(x):
        match x:
            case ir.Item(owner, str(key)) if (owner.name, key) in snapshots:
                xs = snapshots[owner.name, key]
                bounds.append(f"(0 <ₙ length {xs})")
                return f"(get_or {xs} 0 (of_nat 0))"
            case ir.Presence(owner, str(key)) if (owner.name, key) in snapshots:
                return (
                    f"({names['present']} (get_elem? {snapshots[owner.name, key]} 0))"
                )
            case ir.Item(owner, int(key)) if owner.name in snapshots:
                xs = snapshots[owner.name]
                n = f"(length {xs})"
                bounds.append(f"({-key} ≤ₙ {n})" if key < 0 else f"({key} <ₙ {n})")
                at = f"({n} -ₙ {-key})" if key < 0 else str(key)
                return f"(get_or {xs} {at} (of_nat 0))"
            case ir.Sum(owner) if owner.name in snapshots and "sum" in names:
                return f"({names['sum']} {snapshots[owner.name]})"
            case ir.Length(owner) if owner.name in snapshots and owner.name not in (
                option,
                f"old_{option}",
            ):
                return f"(of_nat (length {snapshots[owner.name]}))"
            case ir.Presence(owner, None) if owner.name == option:
                return f"({names['present']} {env[owner.name]})"
            case ir.Read(name) if name == option:
                bounds.append(f"({names['present']} {env[name]} ≡ of_nat 1)")
                return f"({names['value']} {env[name]})"
            case ir.Arithmetic(left, op, right):
                if op in SCALARS.values():
                    return primitive(op, render(left), render(right))
                sign = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(op)
                if sign is None:
                    raise OutsideFragment
                return f"({render(left)} {sign} {render(right)})"
            case int() | ir.Read():
                return integer(x, env)
            case _:
                raise OutsideFragment

    return render


def contract(claim, env, snapshots, option, names, bounds):
    render = renderer(env, snapshots, option, names, bounds)
    a, b = render(claim.left), render(claim.right)
    op = claim.op
    if op in (ast.Gt, ast.GtE):
        a, b = b, a
    sign = {
        ast.Eq: "≡",
        ast.NotEq: "≢",
        ast.Lt: "<",
        ast.Gt: "<",
        ast.LtE: "≤",
        ast.GtE: "≤",
    }[op]
    return f"({a} {sign} {b})"


def universal(q, env, snapshots, names, bounds):
    """Use a native natural index, and require safe endpoints for range."""
    xs = snapshots.get(q.owner)
    if xs is None:
        raise OutsideFragment
    value = f"(get_or {xs} k (of_nat 0))"
    claim = contract(q.claim, env | {"$element": value}, snapshots, None, names, bounds)
    if q.upper is None:
        return f"((k : ℕ) → k <ₙ length {xs} → {claim})"
    render = renderer(env, snapshots, None, names, bounds)
    lo = render(q.lower)
    hi = render(q.upper)
    bounds.extend([f"((of_nat 0) ≤ {lo})", f"({hi} ≤ (of_nat (length {xs})))"])
    return f"((k : ℕ) → (up {lo}) ≤ₙ k → k <ₙ (up {hi}) → {claim})"


def all_proof(q):
    params = "k below" if q.upper is None else "k above below"
    return f"(λ {params}. grind (linear, lengths, elements, one_part))"


def reads_current(expr, refs):
    match expr:
        case ir.Item(owner, _):
            return owner.name in refs
        case ir.Arithmetic(left, _, right):
            return reads_current(left, refs) or reads_current(right, refs)
        case _:
            return False


def declarations(fn: ir.Definition, names, first: int, targets, frames, prefix):
    types = {
        "int": "ℤ",
        "list[int]": "List ℤ",
        "int | None": "Option ℤ",
        "dict[str, int]": "Option ℤ",
    }

    layout = Layout(fn, names)
    fields = layout.fields
    option = next((k for k, key, v in fields if v == "int | None"), None)
    inputs = [f"x{i}" for i in range(len(fields))]
    initial, entry, snapshots, refs, env = {}, {}, {}, {}, {}
    for (k, key, kind), arg in zip(fields, inputs, strict=True):
        if (k, key) not in layout.cells:
            env[k] = arg
            continue
        addr = str(layout.cells.index((k, key)))
        name = k if key is None else (k, key)
        old = "old_" + k if key is None else ("old_" + k, key)
        refs[name] = addr
        initial[name] = arg if key is None else f"({names['cell']} {arg})"
        entry[old] = snapshots[old] = initial[name]
        snapshots[name] = f"(out.1 {addr})"
    if "sum" in names:
        env["$sum"] = names["sum"]
    entry.update(initial)
    leaves = {}
    program = encode(fn.body, env, refs, "s", count(), layout, targets, leaves)
    if fn.info.disjoint:
        # Each write preserves the contents of the other parameter cells.
        # The layout uses exactly these natural addresses for loads and stores.
        for a in range(len(layout.cells)):
            for b in range(a):
                i, j = f"(suc {a - 1})", ("zero" if not b else f"(suc {b - 1})")
                apart = f"({j} ≢ {i})"
                same = f"((xs : List ℤ) → {names['put']} s {j} xs {i} ≡ s {i})"
                program = Program(
                    f"(check ({apart} × {same}) {program.term})",
                    f"((omega, (λ xs. {names['frame']} s {j} xs {i} (omega))), (λ separate{a}_{b}. {program.proof}))",
                )
    sig = " ".join(
        f"({x} : {types[kind]})" for x, (_, _, kind) in zip(inputs, fields, strict=True)
    )
    args = " ".join(inputs)
    label = f"goal{first}"
    value_type = "ℤ"
    if fn.info.output.kind == "list[int]":
        value_type = "List ℤ"
        snapshots["result"] = "out.0"
    result = f"({value_type} × {names['heap']})"
    blocks = [
        f"""-- Heap WP program for {fn.name}
abbrev {label} : {sig} → {names["heap"]} → {names["code"]} {result}
{label} {args} s = {program.term}"""
    ]

    pre = []
    positive_sums = []
    for predicate in fn.requires:
        for c in predicate.claims:
            pre.append(contract(c, env, initial, option, names, pre))
        for q in predicate.universals:
            pre.append(universal(q, env, initial, names, pre))
            if fn.info.summation and q.upper is None:
                match q.claim:
                    case ir.Compare(ir.Read("$element"), ast.GtE, 0) | ir.Compare(
                        0, ast.LtE, ir.Read("$element")
                    ):
                        positive_sums.append(
                            f"{names['sum_pos']} {initial[q.owner]} h{len(pre) - 1}"
                        )
                    case _:
                        pass
    summary = Summary(layout, label, pre, [])
    frames = () if fn.info.disjoint or fn.info.composed else frames
    variants = [
        ("none", f"(some z{i})")
        if kind in ("int | None", "dict[str, int]")
        else (inputs[i],)
        for i, (_, _, kind) in enumerate(fields)
    ]
    for post in (*fn.ensures, *frame_contract(fn, frames, prefix)):
        if post.guarded or post.exact:
            raise OutsideFragment
        premises = pre.copy()
        for c in post.when:
            guard_bounds: list[str] = []
            fact = contract(c, env, initial, option, names, guard_bounds)
            for check in dict.fromkeys(guard_bounds):
                guard_goal = f"goal{first + len(blocks)}"
                hyp = "".join(f"{p} → " for p in premises)
                bind_names = " ".join(f"h{i}" for i in range(len(premises)))
                guard_decl = (
                    f"-- Guard safety for {fn.name}\n{guard_goal} : {sig} → {hyp}{check}"
                )
                for scope in product(*variants):
                    actual = " ".join(scope)
                    guard_decl += f"\n{guard_goal} {actual} {bind_names} = {_BOUNDS}"
                blocks.append(guard_decl)
            premises.append(fact)
        if post.skip_if:
            if post.skip_if.op is not ast.Eq:
                raise OutsideFragment
            guard = replace(post.skip_if, op=ast.NotEq)
            skip_bounds: list[str] = []
            premises.append(contract(guard, env, entry, option, names, skip_bounds))
            if skip_bounds:
                raise OutsideFragment
        bounds = []
        claims = [
            contract(c, env | {"result": "out.0"}, snapshots, option, names, bounds)
            for c in post.claims
        ]
        claims.extend(
            universal(q, env | {"result": "out.0"}, snapshots, names, bounds)
            for q in post.universals
        )
        checks = list(dict.fromkeys(bounds))
        predicate = conjunction(checks + claims)
        prop = f"goal{first + len(blocks)}"
        blocks.append(f"""abbrev {prop} : {sig} → {result} → Type 0
{prop} {args} out = {predicate}""")
        aggregate = None
        if fn.info.summation:
            aggregate = f"omega (linear, lengths, {names['sum_push']})"
            if positive_sums:
                aggregate = f"first_of ({aggregate}, omega (linear, {', '.join(positive_sums)}))"
        proof = program.proof.format(
            **{
                label: pair(
                    [_BOUNDS] * len(checks)
                    + [
                        aggregate
                        or (
                            tactic
                            if reads_current(c.left, refs)
                            or reads_current(c.right, refs)
                            else _PROOF
                        )
                        for c in post.claims
                    ]
                    + [all_proof(q) for q in post.universals]
                )
                for tactic, label in leaves.items()
            }
        )
        theorem = f"goal{first + len(blocks)}"
        summary.posts.append((prop, theorem, premises[len(pre) :]))
        hypotheses = "".join(f"{c} → " for c in premises)
        binders = " ".join(f"h{i}" for i in range(len(premises)))
        statement = f"""-- Heap WP for {fn.name}
{theorem} : {sig} → {hypotheses}{prop} {args} ({names["run"]} ({label} {args} {layout.start(inputs)}))"""
        for scope in product(*variants):
            actual = " ".join(scope)
            start = layout.start(scope)
            context = (
                f"let s : {names['heap']} = {start} in "
                if fn.callees or fn.info.disjoint or fn.info.summation
                else ""
            )
            statement += f"""
{theorem} {actual} {binders} =
  {context}{names["sound"]} ({label} {actual} {start}) ({prop} {actual}) ({proof})"""
        blocks.append(statement)
    targets[fn.name] = summary
    return blocks
