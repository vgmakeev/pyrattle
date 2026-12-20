"""Differential execution against Rattle's AnTT machine with an empty schedule."""

from hashlib import sha256
from itertools import product
from math import prod
from typing import Any

from .frontend import PRELUDE, Crate, evaluate, query, single
from .reader import Function, Unsupported, bounds, functions, parse

IMPORTS = """from RattleDenotation.Operations use Invocation, call
from RattleReference.Prelude use same_text, if◌then◌else◌, ◌&&◌
from RattleDenotation.Program use Program
from RattleReference.Program.Linking use link
from RattleMachineTests.Run use ending_from, first_memory
from RattleMachineTests.Script use no_scripts
from RattleLanguage.Types use scalar
from RattleLanguage.Syntax use u8, u16, u32, u64, u128, i8, i16, i32, i64, i128, int, bool, unit,
    user_abort, heap_overflow, type_overflow, stack_overflow, table_overflow
from RattleLanguage.Value use int, bool, unit
from RattleIntegers.Integer use pos, negsuc
from RattleMachine.Machine use returned, faulted, aborted
from std.Bool use true, false
from std.Option use some, none
"""

OBSERVE = """
abbrev observe : Program → Invocation → List ℕ
observe whole request = elim (ending_from whole (no_scripts whole)
    request [] (first_memory whole (no_scripts whole))) [
    | some (returned (int _ (pos n)), []) ↦ [ 0, n ]
    | some (returned (int _ (negsuc n)), []) ↦ [ 1, n ]
    | some (returned (bool true), []) ↦ [ 2, 1 ]
    | some (returned (bool false), []) ↦ [ 2, 0 ]
    | some (returned unit, []) ↦ [ 3 ]
    | some (aborted user_abort, []) ↦ [ 4, 0 ]
    | some (aborted heap_overflow, []) ↦ [ 4, 1 ]
    | some (aborted type_overflow, []) ↦ [ 4, 2 ]
    | some (aborted stack_overflow, []) ↦ [ 4, 3 ]
    | some (aborted table_overflow, []) ↦ [ 4, 4 ]
    | some (faulted, []) ↦ [ 5 ]
    | _ ↦ [ 6 ]
  ]

sample : Outcome (List (List ℕ))
"""
ABORTS = (
    "user_abort",
    "heap_overflow",
    "type_overflow",
    "stack_overflow",
    "table_overflow",
)


def concrete(kind: str) -> str:
    if kind in ("bool", "unit"):
        return kind
    bounds(kind)
    return "(int " + kind.replace("size", "64") + ")"


def argument(kind: str, x: Any) -> str:
    if kind == "bool" and type(x) is bool:
        return "bool true" if x else "bool false"
    if kind == "unit" and x is None:
        return "unit"
    if type(x) is int:
        lo, hi = bounds(kind)
        if lo <= x <= hi:
            n = f"pos {x}" if x >= 0 else f"negsuc {-1 - x}"
            return f"int {kind.replace('size', '64')} ({n})"
    raise Unsupported(f"invalid machine input for {kind}: {x!r}")


def invocation(index: int, fn: Function, args: list[Any]) -> str:
    operands = [argument(kind, x) for kind, x in zip(fn.params, args, strict=True)]
    values = "[ " + ", ".join(operands) + " ]" if operands else "[]"
    return f"call (record {{ id = {index}; generic_args = [] }}) {values} (scalar {concrete(fn.result)})"


def simulate(
    source: bytes | list[Crate],
    files: dict[str, bytes],
    cases: dict[str, list[list[Any]]],
):
    functions_by_name = {
        fn.name: (i, fn)
        for i, fn in functions(files["module.mir.txt"].decode()).items()
    }
    identities = []
    requests = []
    inputs = []
    if not isinstance(cases, dict):
        raise Unsupported("expected a mapping of names to input rows")
    for name, rows in cases.items():
        if name not in functions_by_name or not isinstance(rows, list) or not rows:
            raise Unsupported(f"invalid machine cases for {name}")
        i, fn = functions_by_name[name]
        if name.startswith("instance_"):
            raise Unsupported("select a concrete entry point for the machine")
        identities.append(f'same_text (item crates.items {i}).name (text "{name}")')
        for args in rows:
            if not isinstance(args, list):
                raise Unsupported("expected an argument list")
            if len(args) != len(fn.params):
                raise Unsupported(f"wrong arity for {name}")
            requests.append(invocation(i, fn, args))
            inputs.append((name, args))
    if not requests:
        raise Unsupported("no machine inputs")
    crates = single(source) if isinstance(source, bytes) else source
    expected = []
    # Recheck the Python reader's ID / name association against the newly linked program.
    condition = " && ".join(f"({test})" for test in identities)

    def batch_results(batch: list[str]) -> list[Any]:
        term = "map (observe (link (λ _. none) crates)) [ " + ", ".join(batch) + " ]"
        program = query(
            crates,
            IMPORTS + PRELUDE,
            declaration=OBSERVE,
            result=f"if {condition} then {term} else []",
        )
        try:
            response = evaluate(program)
        except RuntimeError as exc:
            if len(batch) < 2 or "StoreBytes" not in str(exc):
                raise
            mid = len(batch) // 2
            return batch_results(batch[:mid]) + batch_results(batch[mid:])
        tag, rows = parse(response)
        if tag != "accepted" or not isinstance(rows, list) or len(rows) != len(batch):
            raise Unsupported(
                "invalid machine response or mismatched function identity"
            )
        return rows

    for start in range(0, len(requests), 256):
        expected.extend(batch_results(requests[start : start + 256]))
    return list(zip(inputs, expected, strict=True))


def compare(python: bytes, results) -> dict[str, Any]:
    code = compile(python, "<generated>", "exec")
    reports = []
    for (name, args), expected in results:
        if expected == [6]:
            raise Unsupported(f"machine produced no supported outcome for {name}{args}")
        # Reuse bytecode only. Each machine call starts with fresh global state.
        env: dict[str, Any] = {"__name__": "__pyrattle__"}
        exec(code, env)  # noqa: S102 - explicitly requested execution of trusted generated Python
        try:
            value = env[name](*(x if x is not None else () for x in args))
        except env["_Abort"] as exc:
            value = exc.args[0]
            actual = [4, ABORTS.index(value)]
        except ArithmeticError as exc:
            # A fault places no constraint on the backend. Record only the diagnostic.
            if expected != [5]:
                raise Unsupported(
                    f"unexpected Python diagnostic for {name}{args}: {exc}"
                ) from exc
            reports.append(
                {
                    "function": name,
                    "inputs": args,
                    "machine": "fault",
                    "diagnostic": type(exc).__name__,
                }
            )
            continue
        else:
            if type(value) is bool:
                actual = [2, int(value)]
            elif type(value) is int:
                actual = [0, value] if value >= 0 else [1, -1 - value]
            elif value == ():
                actual = [3]
            else:
                raise Unsupported(f"invalid result for {name}{args}")
        if expected != actual:
            raise Unsupported(
                f"machine mismatch for {name}{args}: expected {expected}, got {actual}"
            )
        reports.append(
            {
                "function": name,
                "inputs": args,
                "machine": "abort" if actual[0] == 4 else "return",
                "value": value,
            }
        )
    return {
        "oracle": "RattleMachineTests.Run.ending_from",
        "schedule": [],
        "verified": False,
        "python_sha256": sha256(python).hexdigest(),
        "cases": reports,
    }


def domain(kind: str) -> tuple[list[Any] | range, int]:
    if kind == "bool":
        return [False, True], 2
    if kind == "unit":
        return [None], 1
    low, high = bounds(kind)
    return range(low, high + 1), high - low + 1


def enumerate_inputs(fn: Function, limit: int) -> list[list[Any]]:
    axes = [domain(k) for k in fn.params]
    size = prod(n for _, n in axes)
    if size > limit:
        raise Unsupported(
            f"{fn.name} needs {size} cases, remaining exhaustive limit {limit}"
        )
    return [list(row) for row in product(*(axis for axis, _ in axes))]


def validate_cases(
    source: bytes | list[Crate],
    files: dict[str, bytes],
    cases,
    exhaustive: tuple[str, ...] = (),
    limit: int = 4096,
):
    cases = dict(cases)
    domains = {}
    if exhaustive:
        by_name = {
            f.name: f for f in functions(files["module.mir.txt"].decode()).values()
        }
        for name in exhaustive:
            if name not in by_name or name in cases:
                raise Unsupported(f"unknown or duplicate exhaustive target {name}")
            fn = by_name[name]
            cases[name] = enumerate_inputs(fn, limit)
            size = len(cases[name])
            limit -= size
            domains[name] = {"params": list(fn.params), "size": size}
    results = simulate(source, files, cases)
    report = compare(files["module.py"], results)
    for name, entry in domains.items():
        outcomes = [r["machine"] for r in report["cases"] if r["function"] == name]
        if len(outcomes) != entry["size"]:
            raise Unsupported("incomplete exhaustive run")
        entry.update(
            visited=len(outcomes),
            returns=outcomes.count("return"),
            aborts=outcomes.count("abort"),
            faults=outcomes.count("fault"),
        )
    report["exhaustive"] = domains
    report["mir_sha256"] = sha256(files["module.mir.txt"]).hexdigest()
    return report
