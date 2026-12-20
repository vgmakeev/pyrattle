"""Prove element accesses in a loop over a stack of integers.

At the loop head we retain the top K elements. A temporary rise of P pushes
needs K+P slots so no live element is displaced by an intermediate append.
On paths that shrink the stack across iterations, the induction additionally
proves the entire stack fits in K at every head. Unused slots are padding.
"""

from dataclasses import dataclass

from . import python_ir as ir
from .values import fail


def depth(x, snapshot=None) -> int:
    """Number of suffix cells needed to evaluate an expression or instruction."""
    match x:
        case ir.Index(owner, key, _, None) | ir.Item(owner, key):
            if owner.name == snapshot:
                return 0
            if type(key) is not int or key >= 0:
                fail(owner.lineno, "resizing loops require literal negative indices")
            return -key
        case ir.Arithmetic(a, _, b) | ir.Compare(a, _, b):
            return max(depth(a, snapshot), depth(b, snapshot))
        case ir.Negate(inner):
            return depth(inner, snapshot)
        case ir.Junction(_, parts) | ir.Predicate(_, parts) | (tuple() as parts):
            return max((depth(item, snapshot) for item in parts), default=0)
        case ir.Pop(_, target):
            return int(target is not None)
        case ir.Store(_, None, value) | ir.Assign(_, value) | ir.Return(value):
            return depth(value, snapshot)
        case _:
            return 0


def trajectory(body):
    """Conservative entry demand, min/max net change and peak over all paths."""
    need = lo = hi = peak = 0
    for step in body:
        if isinstance(step, ir.Branch):
            a, b = trajectory(step.yes), trajectory(step.no)
            need = max(need, max(depth(step.test), a[0], b[0]) - lo)
            peak = max(peak, hi + max(a[3], b[3]))
            lo += min(a[1], b[1])
            hi += max(a[2], b[2])
        else:
            need = max(need, depth(step) - lo)
            delta = int(isinstance(step, ir.Store) and step.index is None) - int(
                isinstance(step, ir.Pop)
            )
            lo += delta
            hi += delta
            peak = max(peak, hi)
    return need, lo, hi, peak


def slot(i: int) -> str:
    return f"$tail{i}"


@dataclass(frozen=True)
class Window:
    width: int
    limit: int | None
    head: int
    exit: int

    @classmethod
    def plan(cls, loop, returned, ensures, start, info, root):
        need, net, _, peak = trajectory(loop.body)
        head = depth((loop.invariant, loop.test, loop.measure))
        exit_depth = max(
            depth(returned), depth(ensures, "old_" + root if root else None)
        )
        if not (head or exit_depth or any_access(loop.body)):
            return cls(0, None, 0, 0)
        keep = max(need, head, exit_depth)
        limit = None
        if net < 0:
            if type(start) is not int:
                fail(loop.lineno, "shrinking stack reads require a fixed initial size")
            limit = max(start, keep)
            keep = limit
        elif type(start) is not int and (
            info.prefix or keep > info.suffix or info.suffix > 1
        ):
            fail(loop.lineno, "variable-size stack reads require one known top slot")
        if keep + peak > 128:
            fail(loop.lineno, "stack window exceeds 128 slots")
        return cls(keep + peak, limit, head, exit_depth)

    def initialize(self, values, line):
        return [
            ir.Assign(slot(i), values[-i] if i <= len(values) else 0, line)
            for i in range(1, self.width + 1)
        ]

    def push(self, value, line):
        if self.width:
            # Evaluate against the old stack before shifting any referenced slot.
            yield ir.Assign("$pending", value, line)
            for i in range(self.width, 1, -1):
                yield ir.Assign(slot(i), ir.Read(slot(i - 1), line), line)
            yield ir.Assign(slot(1), ir.Read("$pending", line), line)

    def pop(self, target, line):
        if target is not None:
            yield ir.Assign(target, ir.Read(slot(1), line), line)
        if self.width:
            for i in range(1, self.width):
                yield ir.Assign(slot(i), ir.Read(slot(i + 1), line), line)
            yield ir.Assign(slot(self.width), 0, line)


def any_access(body):
    for stmt in body:
        if isinstance(stmt, ir.Branch):
            if depth(stmt.test) or any_access(stmt.yes) or any_access(stmt.no):
                return True
        elif depth(stmt):
            return True
    return False
