"""Model Python values and identity without executing application code."""

import ast
from dataclasses import dataclass
from typing import NoReturn

from . import python_ir as ir
from .schemas import Layout
from .terms import Binary, Term


def fail(line: int, reason: str) -> NoReturn:
    raise ValueError(f"line {line}: {reason}")


def combine(a, op, b) -> Term:
    binary = Binary(op, a, b)
    if binary.size > 16384:
        raise ValueError("arithmetic expression too large")
    return Term(binary, binary.size, a.symbols | b.symbols)


def constant(n: int) -> Term:
    if n < 0:
        return combine(constant(0), ast.Sub, constant(-n))
    # Packed runtime strings can exceed the interpreter's decimal-print limit.
    return Term(n, (len(str(n)) if n.bit_length() <= 2048 else n.bit_length()) + 9)


def comparison(a, op, b):
    if op in (ast.Gt, ast.GtE):
        return combine(b, ast.Lt if op is ast.Gt else ast.LtE, a)
    return combine(a, op, b)


@dataclass(frozen=True)
class Maybe:
    present: Term
    value: Term


@dataclass(frozen=True, eq=False)
class LocalList:
    """An unobserved middle can separate the known prefix and suffix."""

    items: tuple[Term, ...]
    gap: Term | None = None
    prefix: int = 0

    def length(self) -> Term:
        size = constant(len(self.items))
        if self.gap is None:
            return size
        return combine(self.gap, ast.Add, size)

    def require_known(self, key, line):
        if self.gap is not None and not (
            isinstance(key, int) and self.prefix - len(self.items) <= key < self.prefix
        ):
            fail(
                line,
                "symbolic indexing requires @requires(lambda items: len(items) == N)",
            )


@dataclass(frozen=True, eq=False)
class Dictionary:
    entries: dict[str, Maybe]
    other: Term

    def entry(self, key: str) -> Maybe:
        return self.entries.get(key, Maybe(constant(0), constant(0)))

    def length(self) -> Term:
        size = self.other
        for entry in self.entries.values():
            size = combine(size, ast.Add, entry.present)
        return size

    def write(self, key: str, value: Term) -> "Dictionary":
        return Dictionary({**self.entries, key: Maybe(constant(1), value)}, self.other)


type Env = dict[str, Term | Maybe | LocalList | Dictionary]


def inputs(info: Layout, symbols: dict[str, Term]) -> Env:
    env: Env = dict(symbols)
    for name, kind in info.parameters.items():
        if kind == "int | None":
            env[name] = Maybe(symbols[f"{name}.present"], symbols[name])
        elif kind == "list[int]" and not info.model_wp:
            size_hint = info.sizes.get(name, info.list_size)
            if size_hint is None:
                size = symbols[f"{name}.size"]
                n = info.prefix + info.suffix
                slots = tuple(symbols[f"{name}.{i}"] for i in range(n))
                env[name] = LocalList(
                    slots, combine(size, ast.Sub, constant(n)), info.prefix
                )
            else:
                env[name] = LocalList(
                    tuple(symbols[f"{name}.{i}"] for i in range(size_hint))
                )
        elif kind == "dict[str, int]":
            entries = {
                key: Maybe(symbols[f"{name}.has{i}"], symbols[f"{name}.{i}"])
                for i, key in enumerate(info.map_keys)
            }
            env[name] = Dictionary(entries, symbols[f"{name}.other"])
        else:
            continue
        if isinstance(env[name], (LocalList, Dictionary)):
            # Private root follows the original object even after a rebind.
            env[f"@{name}"] = env[name]
    return env


def input_shapes(env: Env):
    """Partition by length only where a prefix and suffix could overlap."""
    for name, value in env.items():
        if isinstance(value, LocalList) and value.gap is not None and value.items:
            length = env[f"{name}.size"]
            for n in range(len(value.items)):
                short = LocalList(value.items[:n])
                yield (
                    {**env, name: short, f"@{name}": short},
                    [comparison(length, ast.Eq, constant(n))],
                )
            yield env, [comparison(constant(len(value.items)), ast.LtE, length)]
            return
    yield env, []


def post_state(original: Env, current: Env, result: Term) -> Env:
    values: Env = dict(original, result=result)
    for name, obj in original.items():
        if name.startswith("@"):
            values[name[1:]] = current[name]
            values[f"old_{name[1:]}"] = obj
    return values


def collection(owner: ir.Read, env: Env) -> LocalList | Dictionary:
    value = env.get(owner.name)
    if not isinstance(value, (LocalList, Dictionary)):
        fail(owner.lineno, "expected an integer list or dictionary")
    return value


def checked_value(entry: Maybe, line, kind, check) -> Term:
    if check is None:
        fail(line, f"{kind} needs a checked access")
    check(line, kind, comparison(entry.present, ast.Eq, constant(1)))
    return entry.value


def number(node: ir.Scalar, env: Env, check=None, *, predicate=False) -> Term:
    match node:
        case int(n):
            return constant(n)
        case ir.Read(name, line):
            value = env.get(name)
            if isinstance(value, Maybe):
                return checked_value(value, line, "optional value present", check)
            if not isinstance(value, Term):
                fail(line, f"expected a bound integer {name}")
            return value
        case ir.Sum(owner):
            fail(owner.lineno, "sum requires direct WP in bodies and postconditions")
        case ir.Length(owner):
            return collection(owner, env).length()
        case ir.Arithmetic(left, op, right):
            return combine(
                number(left, env, check, predicate=predicate),
                op,
                number(right, env, check, predicate=predicate),
            )
        case ir.Presence(owner, key):
            obj = env.get(owner.name)
            if isinstance(obj, Dictionary) and key is not None:
                return obj.entry(key).present
            if key is None:
                if isinstance(obj, Maybe):
                    return obj.present
                if isinstance(obj, Term):
                    return constant(1)
            fail(
                owner.lineno,
                "expected an optional integer or dictionary membership test",
            )
        case ir.Item(owner, key):
            if not predicate:
                fail(owner.lineno, "put indexed reads in a separate assignment")
            item = collection(owner, env)
            if isinstance(item, Dictionary) and isinstance(key, str):
                return checked_value(
                    item.entry(key), owner.lineno, "dictionary key present", check
                )
            if isinstance(item, LocalList) and isinstance(key, int):
                if item.gap is not None and check is None:
                    fail(owner.lineno, "precondition indexing requires a fixed length")
                item.require_known(key, owner.lineno)
                if -len(item.items) <= key < len(item.items):
                    return item.items[key]
                if check is not None:
                    check(
                        owner.lineno,
                        "contract index in range",
                        comparison(constant(0), ast.Lt, constant(0)),
                    )
                    return constant(0)
            fail(owner.lineno, "invalid contract index")
