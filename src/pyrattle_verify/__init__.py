"""Runtime predicates and import-time AnTT verification."""

import ast
import inspect
import operator
import os
import subprocess
import warnings
from collections.abc import Callable
from contextlib import nullcontext
from contextvars import ContextVar
from functools import lru_cache, wraps
from pathlib import Path
from types import CodeType
from typing import Any, Protocol
from weakref import WeakKeyDictionary

from .linking import Dependency
from .linking import dependencies as sibling_sources
from .optional_imports import parse
from .schemas import Column, Layout

# Only the decorator nearest the Python function creates an activation.
# Context-local immutable entries keep siblings and independent tasks separate.
_measures: ContextVar[tuple[tuple[CodeType, int | None], ...]] = ContextVar(
    "pyrattle_measures", default=()
)


class Ghost:
    """Optional marker for contract-only state."""


class ContractError(ValueError):
    """A runtime precondition or postcondition failed."""


class _Decorator(Protocol):
    def __call__[**P, R](self, fn: Callable[P, R], /) -> Callable[P, R]: ...


def _contract(predicate: Callable[..., bool], *, post: bool) -> _Decorator:
    fields = inspect.signature(predicate).parameters

    def decorate[**P, R](fn: Callable[P, R]) -> Callable[P, R]:
        sig = inspect.signature(fn)
        code = getattr(fn, "__code__", None)
        track = isinstance(code, CodeType) and (
            "decreases" in code.co_names or "decreases" in code.co_freevars
        )
        allowed = set(sig.parameters)
        if "result" in allowed:
            raise TypeError("result is reserved for postconditions")
        if post:
            allowed.add("result")
        snapshots = {
            key: key[4:]
            for key in fields
            if post
            and key not in sig.parameters
            and key.startswith("old_")
            and key[4:] in sig.parameters
        }
        if extra := set(fields) - allowed - snapshots.keys():
            raise TypeError(f"Unknown contract parameters {sorted(extra)}")

        def check(values):
            if predicate(**{key: values[key] for key in fields}) is not True:
                phase = "postcondition" if post else "precondition"
                raise ContractError(
                    f"{getattr(fn, '__name__', type(fn).__name__)} failed its {phase}"
                )

        @wraps(fn)
        def checked(*args: P.args, **kwargs: P.kwargs) -> R:
            bound = sig.bind(*args, **kwargs)
            bound.apply_defaults()
            if not post:
                check(bound.arguments)
            before = {}
            for key, source in snapshots.items():
                obj = bound.arguments[source]
                from .protocols import Adapter

                if isinstance(obj, Adapter):
                    before[key] = obj._snapshot()
                    continue
                if type(obj) not in (list, dict, set):
                    raise TypeError("old_ snapshots require an exact list, set or dict")
                before[key] = obj.copy()
            if track and isinstance(code, CodeType):
                token = _measures.set((*_measures.get(), (code, None)))
                try:
                    value = fn(*args, **kwargs)
                finally:
                    _measures.reset(token)
            else:
                value = fn(*args, **kwargs)
            if post:
                check(dict(bound.arguments, **before, result=value))
            return value

        return checked

    return decorate


def context(*, enter: str, commit: str, rollback: str) -> _Decorator:
    """Declare the Protocol contracts observed at context entry and both exits."""

    def decorate[**P, R](fn: Callable[P, R]) -> Callable[P, R]:
        return fn

    return decorate


def requires(predicate: Callable[..., bool]) -> _Decorator:
    """Check a predicate over named inputs before a call."""
    return _contract(predicate, post=False)


def ensures(predicate: Callable[..., bool]) -> _Decorator:
    """Check a predicate over inputs and result after a normal return."""
    return _contract(predicate, post=True)


_origins: WeakKeyDictionary[Callable[..., Any], tuple[Path, str, str]] = (
    WeakKeyDictionary()
)


class VerificationError(RuntimeError):
    """The source could not be verified at import time."""


def _verify_on_import(path: Path) -> bool:
    from .config import local_policy

    if "PYRATTLE_VERIFY_ON_IMPORT" not in os.environ:
        return bool(local_policy(path)[1].get("verify_on_import", True))
    raw = os.environ["PYRATTLE_VERIFY_ON_IMPORT"].strip().lower()
    return raw not in {"0", "false", "off", "no"}


def _module_entries(
    source: str,
    functions: Any,
    siblings: tuple[Dependency, ...],
) -> dict[tuple[str, int], tuple[Layout, frozenset[str]]]:
    # Cache source facts only. Separate imports of the same text have distinct globals.
    tree = parse(source)
    definitions = {
        n.name: n for n in tree.body if isinstance(n, (ast.FunctionDef, ast.ClassDef))
    }
    models = {name for name, n in definitions.items() if isinstance(n, ast.ClassDef)}
    models.update(
        a.name
        for n in tree.body
        if isinstance(n, ast.ImportFrom) and n.module in {"enum", "datetime", "decimal"}
        for a in n.names
    )
    models.update(k for dep in siblings for k in dep.names)
    dependencies = {}
    for name, node in definitions.items():
        # Read call targets, not arbitrary loads of locals named like helpers.
        refs = {
            n.func.id
            for n in ast.walk(node)
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
        }
        references = refs & (
            definitions.keys()
            | {name for d in siblings for name in d.names}
            | {
                "isinstance",
                "len",
                "range",
                "all",
                "any",
                "sum",
                "abs",
                "min",
                "max",
                "decreases",
                "invariant",
                "ValueError",
            }
        )
        references.update(
            n.id for n in ast.walk(node) if isinstance(n, ast.Name) and n.id in models
        )
        dependencies[name] = references

    def closure(name: str):
        pending = list(dependencies[name])
        seen: set[str] = set()
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(dependencies.get(key, ()))
        return frozenset(seen)

    return {
        (f.node.name, f.node.first_line): (f.info, closure(f.node.name))
        for f in functions
    }


@lru_cache(maxsize=32)
def _verify_module(
    source: str,
    siblings: tuple[Dependency, ...] = (),
) -> dict[tuple[str, int], tuple[Layout, frozenset[str]]]:
    from .backend import check_source

    report, functions = check_source(source, require_ir=True, siblings=siblings)
    if report["status"] != "proven":
        raise VerificationError(str(report))
    for warning in report.get("warnings", ()):
        warnings.warn(
            f"{warning['function']} [{warning['rule']}] {warning['message']}",
            stacklevel=3,
        )
    return _module_entries(source, functions, siblings)


@lru_cache(maxsize=32)
def _shield_module(
    source: str,
    siblings: tuple[Dependency, ...] = (),
) -> dict[tuple[str, int], tuple[Layout, frozenset[str]]]:
    """Parse verified layouts without invoking AnTT/ty/Ruff (for CI-verified runtimes)."""
    from .standalone import prepare

    tree = parse(source)
    external: dict[str, Any] = {}
    if siblings:
        from .linking import link

        tree, external = link(tree, siblings, check_tools=False)
    functions = [
        f for f in prepare(tree, external=external) if f.node.name not in external
    ]
    return _module_entries(source, functions, siblings)


def _check_field(key: str, value: object, col: Column):
    if col.kind == "list[int]":
        if type(value) is not list or any(type(v) is not int for v in value):
            raise TypeError(f"{key} must be an exact list of integers")
        actual = len(value)
    elif type(value) is int:
        actual = value
    else:
        raise TypeError(f"{key} must be an exact integer")
    compare: dict[type[ast.cmpop], Callable[[int, int], bool]] = {
        ast.Gt: operator.gt,
        ast.GtE: operator.ge,
        ast.Lt: operator.lt,
        ast.LtE: operator.le,
    }
    for op, limit in col.bounds:
        if not compare[op](actual, limit):
            raise ContractError(f"{key} violates its Annotated Field bounds")


def _validate_record(kind, fields):
    from dataclasses import is_dataclass

    if is_dataclass(kind):
        return kind(
            **fields
        )  # Run the checked __post_init__ even for forged instances.
    return kind.model_validate(fields, strict=True)


def _frozen_fields(value, columns, owner, boundary, namespace):
    from dataclasses import fields

    raw = {}
    for item in fields(value):
        name = item.name
        if not hasattr(value, name):
            raise TypeError(f"missing field {name}")
        v = raw[name] = getattr(value, name)
        key = f"{owner}.{name}"
        if boundary and key in boundary.slots:
            boundary.encode(key, v, namespace)
            continue
        col = columns[key if owner != "result" else name]
        if col.kind != "int | None" or v is not None:
            _check_field(key, v, col)
    return raw


def verified[**P, R](fn: Callable[P, R]) -> Callable[P, R]:
    """Verify the source once. Enforce the proven input domain on every call."""
    original = inspect.unwrap(fn)
    path = Path(original.__code__.co_filename)
    try:
        source = path.read_bytes().decode("utf-8")
        siblings = sibling_sources(path, source)
        checked = (
            _verify_module(source, siblings)
            if _verify_on_import(path)
            else _shield_module(source, siblings)
        )
    except ModuleNotFoundError as e:
        raise VerificationError("Install pyrattle-verify[verify] for @verified") from e
    except (
        ValueError,
        SyntaxError,
        OSError,
        subprocess.TimeoutExpired,
        RecursionError,
    ) as e:
        raise VerificationError(f"{path}: {e}") from e
    entry = checked.get((original.__qualname__, original.__code__.co_firstlineno))
    if entry is None:
        raise VerificationError("The function is not a checked module-level definition")
    info, dependencies = entry
    parameters = info.parameters
    namespace = original.__globals__
    builtins_map = original.__builtins__

    def lookup(name: str) -> object:
        if name in namespace:
            return namespace[name]
        if name in builtins_map:
            return builtins_map[name]
        raise VerificationError(f"Unbound verified dependency {name}")

    references = {
        name: lookup(name) for name in dependencies if name != original.__name__
    }
    for dep in siblings:
        for key in dep.names:
            expected_link = (
                path.with_name(dep.module + ".py").resolve(),
                dep.source,
                key,
            )
            linked = lookup(key)
            if inspect.isclass(linked) and any(
                isinstance(stmt, ast.ClassDef) and stmt.name == key
                for stmt in parse(dep.source).body
            ):
                if (
                    linked.__name__ != key
                    or Path(inspect.getfile(linked)).resolve() != expected_link[0]
                ):
                    raise VerificationError(f"Unexpected sibling type {key}")
                continue
            if not inspect.isfunction(linked) or _origins.get(linked) != expected_link:
                raise VerificationError(f"Unexpected sibling binding {key}")
    sig = inspect.signature(original)
    primitives: dict[str, type] = {"int": int, "bytes": bytes, "str": str, "dict": dict}
    structured = {"list[int]", "dict[str, int]", "int | None"}
    expected: dict[str, Any] = {
        key: primitives[kind] if kind in primitives else original.__globals__[kind]
        for key, kind in parameters.items()
        if kind not in structured and key not in info.maps and kind != "sum"
    }

    def validate_variant(value):
        from .records import validate

        for kind in info.union.kinds:
            if type(value) is namespace[kind]:
                validate(value, kind, info, namespace)
                return
        raise TypeError("expected exact variant")

    @wraps(fn)
    def invoke(*args: P.args, **kwargs: P.kwargs) -> R:
        for name, reference in references.items():
            if lookup(name) is not reference:
                raise VerificationError(f"Verified dependency {name} was replaced")
        bound = sig.bind(*args, **kwargs)
        mutable: dict[int, str] = {}
        watched: list[tuple[str, Any]] = []
        for key, value in bound.arguments.items():
            domain = parameters[key]
            if domain in info.nested or domain == "sum" or key in info.views:
                from .records import validate

                if domain == "sum":
                    validate_variant(value)
                elif key in info.views:
                    if type(value) is not list:
                        raise TypeError("expected an exact list of records")
                    for row in value:
                        validate(row, info.views[key], info, namespace)
                else:
                    validate(value, domain, info, namespace)
                continue
            if (
                info.boundary
                and key not in info.records
                and info.boundary.guard(key, value, namespace)
            ):
                continue
            if key in info.ports:
                from .protocols import Adapter

                bound.arguments[key] = Adapter(
                    value, info.ports[key], namespace, watched=watched
                )
                continue
            if key in info.maps or domain in {"list[int]", "dict[str, int]"}:
                if id(value) in mutable:
                    raise ContractError(
                        f"{key} and {mutable[id(value)]} must be distinct mutable arguments"
                    )
                mutable[id(value)] = key
                watched.append((key, value))
            if key in info.maps:
                from .functional import guard

                guard(domain, value)
                continue
            if key in info.refinements:
                _check_field(key, value, info.refinements[key])
                continue
            if domain == "int | None":
                if value is not None and type(value) is not int:
                    raise TypeError(f"{key} must be an exact int or None")
                continue
            if domain == "list[int]":
                if type(value) is not list or any(type(v) is not int for v in value):
                    raise TypeError(f"{key} must be an exact list of integers")
                continue
            if domain == "dict[str, int]":
                if type(value) is not dict or any(
                    type(k) is not str or type(v) is not int for k, v in value.items()
                ):
                    raise TypeError(
                        f"{key} must be an exact dict of strings to integers"
                    )
                continue
            kind = expected[key]
            if type(value) is not kind:
                raise TypeError(f"{key} must be an exact {kind.__name__}")
            if kind not in primitives.values():
                from dataclasses import is_dataclass

                if is_dataclass(kind):
                    fields = _frozen_fields(
                        value, info.columns, key, info.boundary, namespace
                    )
                    with info.boundary.context() if info.boundary else nullcontext():
                        _validate_record(kind, fields)
                    continue
                # Instances can be constructed without validation. Validate a
                # fresh mapping, even when the model trusts existing instances.
                fields = {
                    k: getattr(value, k) for k in kind.model_fields if hasattr(value, k)
                }
                if info.boundary:
                    info.boundary.guard(key, value, namespace)
                with info.boundary.context() if info.boundary else nullcontext():
                    bound.arguments[key] = kind.model_validate(fields, strict=True)
        with info.boundary.context() if info.boundary else nullcontext():
            result = fn(*bound.args, **bound.kwargs)
        if info.union and info.union.owner == "result":
            validate_variant(result)
        if info.result_model in info.nested:
            from .records import validate

            validate(result, info.result_model, info, namespace)
            return result
        if info.boundary:
            info.boundary.guard("result", result, namespace)
        if info.result_model is not None:
            from dataclasses import is_dataclass

            cls = namespace[info.result_model]
            if type(result) is not cls:
                raise TypeError(f"expected an exact {info.result_model}")
            if is_dataclass(cls):
                fields = _frozen_fields(
                    result, info.result_fields, "result", info.boundary, namespace
                )
                with info.boundary.context() if info.boundary else nullcontext():
                    _validate_record(cls, fields)
        if info.output.bounds:
            _check_field("result", result, info.output)
        return result

    if original.__name__ in dependencies:
        references[original.__name__] = invoke
    _origins[invoke] = (path.resolve(), source, original.__qualname__)
    return invoke


def invariant(condition: bool) -> None:
    """Check the loop invariant on entry to a runtime iteration."""
    if condition is not True:
        raise ContractError("Loop invariant failed")


def decreases(measure: int) -> None:
    """Check the domain and compare recursive activations of a contracted function."""
    if type(measure) is not int or measure < 0:
        raise ContractError("Loop measure must be a nonnegative integer")
    stack = _measures.get()
    if stack:
        code, current = stack[-1]
        if current is None:
            for parent, previous in reversed(stack[:-1]):
                if parent is code:
                    if previous is None or measure >= previous:
                        raise ContractError("Recursive measure must strictly decrease")
                    break
            _measures.set((*stack[:-1], (code, measure)))
