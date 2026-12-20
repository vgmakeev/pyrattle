"""Quantify over adapter implementations and their laws in each client theorem."""

from dataclasses import dataclass

from . import python_ir as ir
from .certificates import OutsideFragment, assertion, conjunction, integer, pair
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
            self.signature.append(f"({fn} : ({args} : ℤ) → {typ})")
            self.impls.append(fn)
            law = f"law{i}"
            pre, post, _ = self.contract(m, xs, f"({fn} {args})")
            self.laws.append((law, f"(({args} : ℤ) → {pre} → {post})"))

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
            f"(call {typ} ({fn} {x}) {pre} (λ {r}. {post}) (λ {r}. {child.term}))",
            f"({proof}, ({law} {x}), (λ {r} facts{i}. {child.proof}))",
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
        return pair([result, *[env[k] for k in self.fields]])
