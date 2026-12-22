"""Quantify over partial adapter implementations, their laws, and realizability."""

import ast
from dataclasses import dataclass

from . import python_ir as ir
from .certificates import OutsideFragment, assertion, conjunction, integer, pair
from .primitives import Maximum, Minimum
from .scalar_wp import Program, evidence, project


@dataclass(frozen=True)
class Nullable:
    term: str


class Port:
    def __init__(self, info, rules):
        self.owner, self.model = next(iter(info.ports.items()))
        self.fields = [self.owner + "." + k for k in self.model]
        self.names = rules
        self.methods = {}
        self.signature = []
        self.impls = []
        self.laws = []
        for i, (key, m) in enumerate(self.model.methods.items()):
            fn = f"method{i}"
            outputs = [
                "Option ℤ" if m.result == "int | None" else "ℤ" for _ in m.outputs
            ]
            typ = conjunction(outputs + ["ℤ"] * len(self.fields))
            self.methods[self.owner + "." + key] = (fn, typ, m)
            xs = [f"u{k}" for k in range(len(self.fields) + len(m.inputs))]
            args = " ".join(xs)
            self.signature.append(f"({fn} : ({args} : ℤ) → Option {typ})")
            self.impls.append(fn)
            law = f"law{i}"
            pre, post, _ = self.contract(m, xs, "r")
            self.laws.append(
                (
                    law,
                    f"(({args} : ℤ) → {pre} → (r : {typ}) → ({fn} {args}) ≡ some r → {post})",
                )
            )

    def contract(self, m, args, r):
        env = dict(zip(["self." + k for k in self.model] + m.inputs, args, strict=True))
        pre = [assertion(c, env) for p in m.pre for c in p.claims]
        out = project(r, len(self.fields) + len(m.outputs))
        new = env | {"old_self." + k: env["self." + k] for k in self.model}
        for slot in m.outputs:
            value = out.pop(0)
            new[slot] = (
                f"({self.names['value']} {value})"
                if m.result == "int | None"
                else value
            )
        new.update(zip(["self." + k for k in self.model], out, strict=True))
        post = []
        for spec in m.post:
            if m.result == "int | None" and "result" in spec.names and not spec.skip_if:
                raise OutsideFragment
            claim = conjunction([assertion(c, new) for c in spec.claims])
            if spec.skip_if:
                claim = f"(({self.names['present']} {r}.0 ≢ of_nat 0) → {claim})"
            post.append(claim)
        return conjunction(pre) if pre else "(true ≡ true)", conjunction(post), out

    def invoke(self, step, call, env, i, visit):
        if call.name not in self.methods:
            raise OutsideFragment
        fn, typ, m = self.methods[call.name]
        args = [env[k] for k in self.fields] + [integer(a, env) for a in call.args]
        x = " ".join(args)
        r = f"ret{i}"
        pre, post, out = self.contract(m, args, r)
        scope = env | dict(zip(self.fields, out, strict=True))
        if isinstance(step, ir.Assign):
            if m.result == "None":
                raise OutsideFragment
            for k, slot in enumerate(m.outputs):
                output = f"{r}.{k}"
                scope[step.name + slot.removeprefix("result")] = (
                    Nullable(output) if m.result == "int | None" else output
                )
        child = visit(scope)
        proof = evidence(sum(len(p.claims) for p in m.pre), "grind (linear)")
        law = self.laws[self.impls.index(fn)][0]
        return Program(
            f"(pcall {typ} ({fn} {x}) {pre} (λ {r}. {post}) (done none) (λ {r}. {child.term}))",
            f"({proof}, ({law} {x}), (λ aborted{i}. refl), (λ {r} facts{i}. {child.proof}))",
        )

    def optional(self, opt, owner, marker, yes, no, env, i, visit):
        empty, full = (yes, no) if marker == 0 else (no, yes)
        t = visit(empty, env)
        f = visit(full, env | {owner: f"({self.names['value']} {opt.term})"})
        flag = f"({self.names['present']} {opt.term})"
        return Program(
            f"(branch (eqb {flag} (of_nat 0)) {t.term} (check ({flag} ≢ of_nat 0) {f.term}))",
            f"((λ absent{i}. {t.proof}), (λ present{i}. (omega linear, (λ valid{i}. {f.proof}))))",
        )

    def require_values(self, step, env, i, resume):
        """Integer uses require presence, independently of the ty narrowing."""

        def reads(expr):
            match expr:
                case ir.Read(name):
                    yield name
                case ir.Arithmetic(a, _, b) | ir.Compare(a, _, b):
                    yield from reads(a)
                    yield from reads(b)
                case ir.Branch(test, _, _) | ir.Assign(_, test) | ir.Return(test):
                    yield from reads(test)
                case ir.Construct(_, xs) | ir.Call(_, xs) | ir.Junction(_, xs):
                    for x in xs:
                        yield from reads(x)
                case _:
                    return

        for key in reads(step):
            opt = env.get(key)
            if isinstance(opt, Nullable):
                child = resume(env | {key: f"({self.names['value']} {opt.term})"})
                return Program(
                    f"(check (({self.names['present']} {opt.term}) ≢ of_nat 0) {child.term})",
                    f"(omega linear, (λ safe{i}. {child.proof}))",
                )
        return None

    def finish(self, result, env):
        return f"(some {pair([result, *[env[k] for k in self.fields]])})"


def _reads(expr: ir.Scalar) -> set[str]:
    match expr:
        case ir.Read(name):
            return {name}
        case ir.Arithmetic(left, _, right):
            return _reads(left) | _reads(right)
        case _:
            return set()


def _z3_realizability(proto_name: str, method_name: str, model, m, solver):
    """Check `∃ u. pre(u) ∧ ∀ v. ¬post(u, v)` with Z3; return issue dict or status."""
    from .symbolic import conditions
    from .terms import Term
    from .values import Env

    fields = ["self." + k for k in model]
    entry_names = fields + list(m.inputs)
    z3_in = {k: solver.Int(f"in_{i}") for i, k in enumerate(entry_names)}
    pre_terms: Env = {k: Term(k) for k in entry_names}
    pre_claims = [c for p in m.pre for c in conditions(p.claims, pre_terms)]
    pre_z3 = [c.evaluate(z3_in) for c in pre_claims]

    out_fields = list(m.outputs) + fields
    z3_out = {k: solver.Int(f"out_{i}") for i, k in enumerate(out_fields)}
    post_env_z3 = (
        {k: z3_in[k] for k in m.inputs}
        | {"old_self." + k: z3_in["self." + k] for k in model}
        | z3_out
    )
    post_terms: Env = {k: Term(k) for k in post_env_z3}
    quantified = list(z3_out.values())
    present_var = None
    post_z3 = []
    if m.result == "int | None":
        present_var = solver.Int("out_present")
        quantified.append(present_var)
        post_z3.append(solver.Or(present_var == 0, present_var == 1))
    for spec in m.post:
        claims = [c.evaluate(post_env_z3) for c in conditions(spec.claims, post_terms)]
        conj = solver.And(*claims) if len(claims) > 1 else claims[0]
        if spec.skip_if and present_var is not None:
            conj = solver.Implies(present_var != 0, conj)
        post_z3.append(conj)
    post_conj = solver.And(*post_z3) if len(post_z3) > 1 else post_z3[0]

    engine = solver.Solver()
    engine.set(timeout=5000)
    if pre_z3:
        pre_engine = solver.Solver()
        pre_engine.set(timeout=5000)
        pre_engine.add(*pre_z3)
        if pre_engine.check() == solver.unsat:
            return "unrealizable", {
                "status": "inconsistent",
                "kind": "contradictory_protocol_requires",
                "evidence": "z3_unsat",
                "protocol": proto_name,
                "method": method_name,
                "reason": (
                    f"Protocol method {proto_name}.{method_name} has unsatisfiable "
                    "preconditions or domain bounds."
                ),
            }
        engine.add(*pre_z3)
    if quantified:
        engine.add(solver.ForAll(quantified, solver.Not(post_conj)))
    else:
        engine.add(solver.Not(post_conj))
    status = engine.check()
    if status == solver.unsat:
        return "realizable", None
    if status == solver.sat:
        sol = engine.model()
        witness = {
            k: sol.eval(v, model_completion=True).as_long() for k, v in z3_in.items()
        }
        return "unrealizable", {
            "status": "inconsistent",
            "kind": "unrealizable_protocol_contract",
            "evidence": "z3_counterexample",
            "protocol": proto_name,
            "method": method_name,
            "witness": witness,
            "reason": (
                f"Protocol method {proto_name}.{method_name} has an unsatisfiable "
                "postcondition for valid inputs."
            ),
        }
    return "unknown", None


def _candidate_witness(model, m, entry_env: dict[str, str]) -> dict[str, str]:
    """Synthesize a candidate output/post-state expression from linear postconditions."""
    fields = ["self." + k for k in model]
    targets = set(fields) | (set(m.outputs) if m.result != "int | None" else set())
    resolved: dict[str, str] = {k: entry_env[k] for k in m.inputs}
    resolved.update({"old_self." + k: entry_env["self." + k] for k in model})

    # Active claims (skipping `result is None or ...`, which `none` satisfies).
    claims = [c for spec in m.post if not spec.skip_if for c in spec.claims]

    def resolve_equalities():
        progress = True
        while progress:
            progress = False
            for c in claims:
                if c.op is not ast.Eq:
                    continue
                for var, expr in ((c.left, c.right), (c.right, c.left)):
                    if (
                        isinstance(var, ir.Read)
                        and var.name in targets
                        and var.name not in resolved
                        and _reads(expr) <= set(resolved)
                    ):
                        resolved[var.name] = integer(expr, resolved)
                        progress = True

    resolve_equalities()

    # For remaining targets without an equality, try lower bounds, upper bounds, or default.
    for name in list(m.outputs) + fields:
        if name in resolved or name not in targets:
            continue
        lowers: list[ir.Scalar] = []
        uppers: list[ir.Scalar] = []
        for c in claims:
            if (
                isinstance(c.left, ir.Read)
                and c.left.name == name
                and _reads(c.right) <= set(resolved)
            ):
                if c.op is ast.GtE:
                    lowers.append(c.right)
                elif c.op is ast.Gt:
                    lowers.append(ir.Arithmetic(c.right, ast.Add, 1))
                elif c.op is ast.LtE:
                    uppers.append(c.right)
                elif c.op is ast.Lt:
                    uppers.append(ir.Arithmetic(c.right, ast.Sub, 1))
            elif (
                isinstance(c.right, ir.Read)
                and c.right.name == name
                and _reads(c.left) <= set(resolved)
            ):
                if c.op is ast.LtE:
                    lowers.append(c.left)
                elif c.op is ast.Lt:
                    lowers.append(ir.Arithmetic(c.left, ast.Add, 1))
                elif c.op is ast.GtE:
                    uppers.append(c.left)
                elif c.op is ast.Gt:
                    uppers.append(ir.Arithmetic(c.left, ast.Sub, 1))
        if lowers:
            chosen = lowers[0]
            for extra in lowers[1:]:
                chosen = ir.Arithmetic(chosen, Maximum, extra)
            resolved[name] = integer(chosen, resolved)
        elif uppers:
            chosen = uppers[0]
            for extra in uppers[1:]:
                chosen = ir.Arithmetic(chosen, Minimum, extra)
            resolved[name] = integer(chosen, resolved)
        elif name.startswith("self."):
            resolved[name] = resolved["old_" + name]
        else:
            resolved[name] = "(of_nat 0)"
        resolve_equalities()
    return resolved


def check_realizability(functions, solver):
    """Ensure every Protocol method contract is realizable (`∀ u. pre → ∃ r. post`)."""
    from .backend import generate, prove
    from .protocols import Method
    from .schemas import Model
    from .wp_checker import DIV_IMPORTS

    seen: dict[str, Model] = {}
    methods: list[tuple[str, str, Model, Method]] = []
    for fn in functions:
        for param, model in fn.info.ports.items():
            proto_name = fn.info.records.get(param, param)
            if proto_name in seen:
                continue
            seen[proto_name] = model
            for method_name, m in model.methods.items():
                methods.append((proto_name, method_name, model, m))

    if not methods:
        return None

    pending_antt: list[tuple[str, str, Model, Method]] = []
    for proto_name, method_name, model, m in methods:
        if solver is not None:
            status, issue = _z3_realizability(proto_name, method_name, model, m, solver)
            if issue is not None:
                return issue
            if status == "realizable":
                continue
        pending_antt.append((proto_name, method_name, model, m))

    if not pending_antt:
        return None

    # When Z3 is off, also detect provably contradictory Protocol preconditions.
    contradiction_blocks: list[str] = []
    contradiction_owners: list[tuple[str, str]] = []
    if solver is None:
        from .symbolic import conditions
        from .terms import Term
        from .values import Env
        from .witnesses import search

        for proto_name, method_name, model, m in pending_antt:
            if not m.pre:
                continue
            fields = ["self." + k for k in model]
            entry_names = fields + list(m.inputs)
            pre_terms: Env = {k: Term(k) for k in entry_names}
            pre_claims = [c for p in m.pre for c in conditions(p.claims, pre_terms)]
            status, _ = search(entry_names, pre_claims, None, None)
            if status == "sat":
                continue
            xs = [f"u{k}" for k in range(len(entry_names))]
            entry_env = dict(zip(entry_names, xs, strict=True))
            try:
                pre = [assertion(c, entry_env) for p in m.pre for c in p.claims]
            except OutsideFragment:
                continue
            sig = f"({' '.join(xs)} : ℤ) → " if xs else ""
            hyp = "".join(f"{c} → " for c in pre)
            bind = " ".join(xs + [f"h{i}" for i in range(len(pre))])
            contradiction_blocks.append(
                f"-- Contradictory precondition probe for {proto_name}.{method_name}\n"
                f"goal0 : {sig}{hyp}((of_nat 0) < (of_nat 0))\n"
                f"goal0 {bind} = omega linear"
            )
            contradiction_owners.append((proto_name, method_name))

    header = (
        f"{DIV_IMPORTS}\nfrom std.Bool use true\nfrom std.Path use refl\n"
        + generate([])
    )
    for block, (proto_name, method_name) in zip(
        contradiction_blocks, contradiction_owners, strict=True
    ):
        if prove(header + "\n" + block + "\n", 1)["status"] == "proven":
            return {
                "status": "inconsistent",
                "kind": "contradictory_protocol_requires",
                "evidence": "kernel_contradiction",
                "protocol": proto_name,
                "method": method_name,
                "reason": (
                    f"Protocol method {proto_name}.{method_name} has unsatisfiable "
                    "preconditions or domain bounds."
                ),
            }

    # Prove constructive witness goals in AnTT (`--z3 off` or Z3 inconclusive).
    blocks: list[str] = []
    owners: list[tuple[str, str]] = []
    for idx, (proto_name, method_name, model, m) in enumerate(pending_antt):
        fields = ["self." + k for k in model]
        entry_names = fields + list(m.inputs)
        xs = [f"u{k}" for k in range(len(entry_names))]
        entry_env = dict(zip(entry_names, xs, strict=True))
        try:
            witness_env = _candidate_witness(model, m, entry_env)
            pre = [assertion(c, entry_env) for p in m.pre for c in p.claims]
            post_claims = [
                assertion(c, witness_env)
                for spec in m.post
                if not spec.skip_if
                for c in spec.claims
            ]
        except OutsideFragment:
            return {
                "status": "unknown",
                "kind": "unrealizable_protocol_contract",
                "protocol": proto_name,
                "method": method_name,
                "reason": (
                    f"Could not establish realizability of Protocol contract "
                    f"{proto_name}.{method_name}. Try the z3 extra or review the contract."
                ),
            }
        goal_name = f"goal{idx}"
        sig = f"({' '.join(xs)} : ℤ) → " if xs else ""
        hyp = "".join(f"{c} → " for c in pre)
        bind = " ".join(xs + [f"h{i}" for i in range(len(pre))])
        conclusion = conjunction(post_claims) if post_claims else "(true ≡ true)"
        tactic = (
            pair(["first_of (omega (linear, division), grind (linear, division))"] * len(post_claims))
            if post_claims
            else "refl"
        )
        blocks.append(
            f"-- Realizability witness for {proto_name}.{method_name}\n"
            f"{goal_name} : {sig}{hyp}{conclusion}\n"
            f"{goal_name} {bind} = {tactic}"
        )
        owners.append((proto_name, method_name))

    text = header + "\n" + "\n\n".join(blocks) + "\n"
    report = prove(text, len(blocks))
    if report["status"] == "proven":
        return None
    failed = report.get("failed_goal", 0)
    proto_name, method_name = owners[failed if 0 <= failed < len(owners) else 0]
    return {
        "status": "unknown",
        "kind": "unrealizable_protocol_contract",
        "protocol": proto_name,
        "method": method_name,
        "reason": (
            f"Could not establish realizability of Protocol contract "
            f"{proto_name}.{method_name}. Try the z3 extra or review the contract."
        ),
    }


def describe_laws(functions) -> list[dict[str, str]]:
    """Summarize quantified Protocol method laws for transparent reporting."""
    seen: set[tuple[str, str]] = set()
    rows: list[dict[str, str]] = []
    for fn in functions:
        for param, model in fn.info.ports.items():
            proto_name = fn.info.records.get(param, param)
            for method_name, m in model.methods.items():
                if (proto_name, method_name) in seen:
                    continue
                seen.add((proto_name, method_name))
                rows.append(
                    {
                        "protocol": proto_name,
                        "method": method_name,
                        "preconditions": str(sum(len(p.claims) for p in m.pre)),
                        "postconditions": str(sum(len(p.claims) for p in m.post)),
                    }
                )
    return rows
