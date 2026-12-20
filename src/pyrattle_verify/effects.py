"""Infer the frame of a checked call without copying its implementation.

Summaries contain possible changes to caller-visible objects. The values of
changed slots are fresh symbols constrained only by the callee's contracts.
"""

from collections.abc import Callable
from dataclasses import dataclass

from . import python_ir as ir
from .schemas import Layout
from .terms import Term
from .values import Dictionary, Env, LocalList, fail


@dataclass(frozen=True)
class Frame:
    # None denotes the region beyond all overlapping prefix/suffix shapes.
    size: int | None = None
    slots: tuple[int, ...] = ()
    appended: int = 0
    keys: tuple[str, ...] = ()
    removed: int = 0
    resized: bool = False
    arbitrary_index: bool = False

    @property
    def writes(self) -> bool:
        return bool(
            self.arbitrary_index
            or self.slots
            or self.appended
            or self.removed
            or self.resized
            or self.keys
        )


def summarize(original: Env, current: Env, line: int) -> Frame:
    """Compare persistent roots, never the rebindable parameter names."""
    size = None
    slots = []
    appended = removed = 0
    keys = ()
    for name, before in original.items():
        if not name.startswith("@"):
            continue
        after = current[name]
        if isinstance(before, LocalList) and isinstance(after, LocalList):
            n = len(before.items)
            if before.gap is None:
                size = n
            appended = max(0, len(after.items) - n)
            removed = max(0, n - len(after.items))
            if (
                len(after.items) < before.prefix
                or before.gap is not after.gap
                or before.prefix != after.prefix
            ):
                raise ValueError("unsupported list shape change at return")
            for i, old in enumerate(before.items[: len(after.items)]):
                if after.items[i] is not old:
                    # A suffix is relative to the length on entry, even when
                    # the call also appends. Hidden middle slots never move.
                    slots.append(i - n if size is None and i >= before.prefix else i)
        elif isinstance(before, Dictionary) and isinstance(after, Dictionary):
            keys = tuple(
                sorted(
                    k
                    for k, v in after.entries.items()
                    if before.entries.get(k) is not v
                )
            )
        else:
            fail(line, "invalid collection root at return")
    return Frame(size, tuple(slots), appended, keys, removed)


def shape(info: Layout, args: Env) -> int | None:
    """Select the same region as the callee's input partition."""
    for name, domain in info.parameters.items():
        if domain == "list[int]":
            items = args[name]
            if not isinstance(items, LocalList):
                raise ValueError("expected a list argument")
            if info.list_size is not None:
                return info.list_size
            width = info.prefix + info.suffix
            if len(items.items) < width:
                if items.gap is not None:
                    raise ValueError("incomplete list layout at call")
                return len(items.items)
    return None


def check_effects(target: ir.Definition, frames: list[Frame], line: int, in_loop: bool):
    """Mutating callees expose their affected parameters in postconditions."""
    if any(f.resized for f in frames):
        fail(
            line,
            "calls to functions with unbounded list resizing require an explicit frame",
        )
    if not any(f.writes for f in frames):
        return
    if in_loop:
        fail(line, "calls mutating collections inside while are unsupported")
    for name, domain in target.info.parameters.items():
        written = (
            domain == "list[int]"
            and any(f.slots or f.appended or f.removed for f in frames)
        ) or (domain == "dict[str, int]" and any(f.keys for f in frames))
        if written and not any(name in pred.names for pred in target.ensures):
            fail(
                line,
                f"{target.name} must include modified parameter {name} in @ensures",
            )


def apply_frame(
    frame: Frame, args: Env, env: Env, fresh: Callable[[str], Term], line: int
) -> tuple[Env, Env]:
    """Return updated caller bindings and the callee's before/after bindings."""
    updated = env.copy()
    values = args.copy()
    for name, obj in args.items():
        if isinstance(obj, LocalList):
            cells = list(obj.items)
            for index in frame.slots:
                obj.require_known(index, line)
                if not -len(cells) <= index < len(cells):
                    fail(line, "callee frame does not fit the list argument")
                cells[index] = fresh(f"{name}[{index}]")
            if frame.removed:
                # Indices are relative to the entry shape. Truncate only
                # after updates, and never remove an unobserved middle slot.
                if frame.removed > len(cells) - obj.prefix:
                    fail(line, "callee removal exceeds the known list suffix")
                del cells[-frame.removed :]
            cells.extend(fresh(f"{name} append {i}") for i in range(frame.appended))
            after = LocalList(tuple(cells), obj.gap, obj.prefix)
        elif isinstance(obj, Dictionary):
            after = obj
            for key in frame.keys:
                after = after.write(key, fresh(f"{name}[{key!r}]"))
        else:
            continue
        values[f"old_{name}"] = obj
        values[name] = after
        for alias, value in env.items():
            if value is obj:
                updated[alias] = after
    return updated, values


def describe(
    info: Layout, frames: list[Frame]
) -> dict[str, dict[str, list[int] | list[str]]]:
    """Conservative union of the changes on normal return, for CLI clients."""
    result: dict[str, dict[str, list[int] | list[str]]] = {}
    for name, kind in info.parameters.items():
        if kind == "list[int]":
            if any(f.resized for f in frames):
                result[name] = {"possible_changes": ["length", "elements"]}
                continue
            if any(f.arbitrary_index for f in frames):
                result[name] = {"possible_changes": ["elements"]}
                continue
            result[name] = {
                "may_change_indices": sorted({i for f in frames for i in f.slots}),
                "possible_append_counts": sorted({f.appended for f in frames}),
            }
            if any(f.removed for f in frames):
                result[name]["possible_removal_counts"] = sorted(
                    {f.removed for f in frames}
                )
        elif kind == "dict[str, int]":
            result[name] = {
                "may_write_keys": sorted({k for f in frames for k in f.keys})
            }
    return result


def contract_view(values: Env, fixed_size: int | None) -> Env:
    """A fixed-size precondition proves the unobserved middle is empty.

    The caller keeps its original shape for subsequent mutations. Only the
    callee's contracts need an exact view for negative indices.
    """
    if fixed_size is None:
        return values
    return {
        k: LocalList(v.items) if isinstance(v, LocalList) and v.gap is not None else v
        for k, v in values.items()
    }
