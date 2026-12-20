"""Instantiate a proved contract on a projection of the caller's heap."""

import ast
import re
from dataclasses import dataclass

from . import python_ir as ir
from .certificates import OutsideFragment, conjunction, integer, pair
from .effects import Frame
from .scalar_wp import Callee, Program, evidence, invoke, project


def fixed_frame(fn, frames):
    """WP-only candidate for a fixed list. The kernel still proves each equality."""
    n = fn.info.list_size
    if n is None:
        return ()
    touched = set()
    for name in fn.callees:
        for frame in frames.get(name, ()):
            if frame.resized or frame.appended or frame.removed:
                return ()
            touched.update(frame.slots)
    pending = list(fn.body)
    while pending:
        step = pending.pop()
        if isinstance(step, ir.Branch):
            pending.extend(step.yes)
            pending.extend(step.no)
        elif isinstance(step, (ir.Loop, ir.Pop)):
            return ()
        elif isinstance(step, ir.Store) and not isinstance(step.index, str):
            if type(step.index) is not int:
                return ()
            touched.add(step.index if step.index >= 0 else step.index + n)
    return (Frame(size=n, slots=tuple(sorted(touched))),)


def frame_contract(fn, frames, prefix):
    """Treat the effect analysis as a source of conjectures, never as evidence."""
    key = next((k for k, v in fn.info.parameters.items() if v == "list[int]"), None)
    if key is None or not frames or any(f.resized for f in frames):
        return ()
    deltas = {f.appended - f.removed for f in frames}
    if len(deltas) != 1:
        return ()
    delta = deltas.pop()
    new, old = ir.Read(key, 0), ir.Read("old_" + key, 0)
    length = ir.Arithmetic(ir.Length(old), ast.Add, delta) if delta else ir.Length(old)
    claims = [ir.Compare(ir.Length(new), ast.Eq, length)]
    extra = []
    n = fn.info.list_size
    if n is not None:
        if any(f.appended or f.removed for f in frames):
            return ()
        for i in range(n):
            if all(i not in f.slots for f in frames):
                claims.append(ir.Compare(ir.Item(new, i), ast.Eq, ir.Item(old, i)))
    else:
        # For arbitrary lengths a suffix update can overlap a caller's prefix.
        # Only assert preservation beyond that overlap, including short shapes.
        general = [f for f in frames if f.size is None]
        margin = max(
            (max([f.removed, *(-j for j in f.slots)]) for f in general), default=0
        )
        short = max((f.size for f in frames if f.size is not None), default=0)
        for i in range(prefix):
            if not general or any(i in f.slots for f in general):
                continue
            bound = max(i + margin, short)
            # Guards refer to the argument at entry, claims to the final heap.
            guard = ir.Compare(ir.Length(new), ast.Gt, bound)
            unchanged = ir.Compare(ir.Item(new, i), ast.Eq, ir.Item(old, i))
            extra.append(
                ir.Predicate(frozenset(), (unchanged,), False, 0, when=(guard,))
            )
    return (ir.Predicate(frozenset(), tuple(claims), False, 0), *extra)


@dataclass
class Layout:
    fn: ir.Definition
    names: dict[str, str]

    @property
    def fields(self):
        return [
            (name, key, kind)
            for name, kind in self.fn.info.parameters.items()
            for key in (self.fn.info.map_keys if kind == "dict[str, int]" else (None,))
        ]

    @property
    def cells(self):
        return [
            (k, key)
            for k, key, kind in self.fields
            if kind in ("list[int]", "dict[str, int]")
        ]

    def start(self, args):
        heap = "(λ j. [])"
        for (k, key, kind), arg in zip(self.fields, args, strict=True):
            if (k, key) in self.cells:
                addr = self.cells.index((k, key))
                xs = arg if key is None else f"({self.names['cell']} {arg})"
                heap = f"({self.names['put']} {heap} {addr} {xs})"
        return heap


@dataclass
class Summary:
    layout: Layout
    program: str
    premises: list[str]
    posts: list[tuple[str, str, list[str]]]


def application(call, targets, names, env, refs, heap, var, continuation) -> Program:
    target = targets.get(call.name)
    if isinstance(target, Callee):
        return invoke(call, env, var, continuation(var, heap), target, names["run"])
    if not isinstance(target, Summary):
        raise OutsideFragment
    layout = target.layout
    actuals = dict(zip(layout.fn.info.parameters, call.args, strict=True))
    args = []
    addresses = []
    merged = heap
    for name, key, kind in layout.fields:
        expr = actuals[name]
        if kind == "int" and expr is not None:
            args.append(integer(expr, env))
            continue
        if not isinstance(expr, ir.Read) or (name, key) not in layout.cells:
            raise OutsideFragment
        address = refs.get(expr.name if key is None else (expr.name, key))
        if address is None:
            raise OutsideFragment
        addresses.append(address)
        xs = f"({heap} {address})"
        args.append(xs if key is None else f"(get_elem? {xs} 0)")
        cell = layout.cells.index((name, key))
        merged = f"({names['put']} {merged} {address} ({var}.1 {cell}))"
    child = continuation(var + ".0", merged)

    def subst(text):
        return re.sub(r"\bx(\d+)\b", lambda m: args[int(m[1])], text)

    inputs = " ".join(args)
    value = f"({names['run']} ({target.program} {inputs} {layout.start(args)}))"
    pre = [subst(c) for c in target.premises]
    requires = conjunction(pre) if pre else "(true ≡ true)"
    before = " ".join(project("req", len(pre)))
    post = []
    proofs = []
    for prop, theorem, guards in target.posts:
        premise = "".join(f"{subst(c)} → " for c in guards)
        post.append(f"({premise}{prop} {inputs} {var})")
        params = " ".join(f"g{i}" for i in range(len(guards)))
        cite = f"({theorem} {inputs} {before} {params})"
        proofs.append(f"(λ {params}. {cite})" if guards else cite)
    typ = "List ℤ" if layout.fn.info.output.kind == "list[int]" else "ℤ"
    result = Program(
        f"(call ({typ} × {names['heap']}) {value} {requires} (λ {var}. {conjunction(post)}) (λ {var}. {child.term}))",
        f"({evidence(len(pre), 'grind (linear, lengths, elements)')}, (λ req. {pair(proofs)}), (λ {var} facts{var}. {child.proof}))",
    )

    if layout.fn.info.disjoint:
        for i, addr in enumerate(addresses):
            for j, other in enumerate(addresses[:i]):
                left = (
                    ("zero" if addr == "0" else f"(suc {int(addr) - 1})")
                    if addr.isdecimal()
                    else addr
                )
                result = Program(
                    f"(check ({left} ≢ {other}) {result.term})",
                    f"(omega, (λ apart{var}_{i}_{j}. {result.proof}))",
                )
    return result
