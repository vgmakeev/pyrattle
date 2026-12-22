"""Differential fuzzing for PyRattle's direct WP + AnTT pipeline against CPython.

Three complementary checks cover the Python -> IR -> AnTT trust boundary:

1. Exact AnTT normal-form evaluation vs CPython: evaluate the emitted AnTT `run`
   term inside the AnTT kernel (`bridge.normal_form`) on positive, zero and
   negative boundary inputs and assert exact equality with CPython.
2. End-to-end soundness on proven programs: generate batches of randomized
   verified programs across arithmetic/divmod/loops, Layer 2 type models
   (Decimal, date/timedelta, StrEnum, str, bytes), mutable collections
   (list with negative indices/aliasing/append/pop/sum, dict, set) and
   try/except protocol cleanup; prove every batch with full `check_source`
   (`ty`, `ruff`, lowering, AnTT) and hammer the live `@verified` CPython
   functions with dense boundary and randomized inputs.
3. Anti-unsoundness rejection: generate subtly buggy programs across the same
   domains, first confirm with CPython that a genuine counterexample exists
   (an input meeting `@requires` that violates `@ensures` or raises an
   unmodeled exception), then verify in a batched AnTT kernel check that zero
   refuted functions are admitted.
"""

from __future__ import annotations

import ast
import importlib.util
import json
import random
import re
import sys
from collections.abc import Generator
from contextlib import contextmanager
from datetime import date, timedelta
from decimal import Decimal
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

import pytest

import pyrattle_verify
from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source
from pyrattle_verify.native import engine
from pyrattle_verify.standalone import module as standalone_module
from pyrattle_verify.standalone import prepare

_QUOT_RE = re.compile(r"std\.Quot\.mk\s*\(\s*(\d+)\s*,\s*(\d+)\s*\)")
_RUN_DECL_RE = re.compile(r"^abbrev\s+(goal\d+)\s*:\s*\{R\s*:\s*Type 0\}\s*→\s*goal\d+\s+R\s*→\s*R$", re.MULTILINE)
_GOAL_NAME_RE = re.compile(r"^(?:abbrev\s+|data\s+)?(goal\d+)\b", re.MULTILINE)
_FOR_FN_RE = re.compile(r"^-- .*?\bfor ([A-Za-z_][A-Za-z0-9_]*)\b", re.MULTILINE)


def _antt_int(n: int) -> str:
    if n >= 0:
        return f"(of_nat {n})"
    return f"(of_nat 0 - of_nat {-n})"


def _decode_antt_ints(normal_form: str, expected_count: int) -> list[int]:
    values = [int(pos) - int(neg) for pos, neg in _QUOT_RE.findall(normal_form)]
    assert len(values) == expected_count, (
        f"Expected {expected_count} AnTT integers, got {len(values)} from {normal_form!r}"
    )
    return values


def _extract_run_and_programs(antt_text: str) -> tuple[str, dict[str, str]]:
    """Locate the shared `run` symbol and each function's emitted `Code` symbol."""
    run_match = _RUN_DECL_RE.search(antt_text)
    assert run_match is not None, "Could not locate `run` declaration in AnTT output"
    run_name = str(run_match.group(1))

    programs: dict[str, str] = {}
    for block in antt_text.split("\n\n"):
        fn_match = _FOR_FN_RE.search(block)
        if fn_match is None:
            continue
        fn_name = str(fn_match.group(1))
        if fn_name in programs:
            continue
        prog_match = re.search(
            r"^abbrev\s+(goal\d+)\s*:.*?→\s*goal\d+\s+ℤ\s*$", block, re.MULTILINE
        )
        if prog_match is not None:
            programs[fn_name] = str(prog_match.group(1))
    return run_name, programs


def _eval_antt_batch(antt_text: str, expressions: list[str]) -> list[int]:
    """Evaluate a batch of `ℤ` AnTT expressions in one `normal_form` kernel call."""
    assert expressions
    sample_type = " × ".join(["ℤ"] * len(expressions))
    sample_value = ", ".join(expressions)
    probe = f"{antt_text}\nsample : {sample_type}\nsample = ({sample_value})\n"
    bridge, lib = engine()
    with TemporaryDirectory(prefix="pyrattle-fuzz-nf-") as folder:
        root = Path(folder)
        config = {
            "name": "checks",
            "src": ".",
            "native-extensions": ["nat"],
            "mounts": {"std": str(lib), "native": str(lib / "native")},
        }
        (root / "antt-project.json").write_text(json.dumps(config), encoding="utf-8")
        (root / "Lib.antt").write_text(probe, encoding="utf-8")
        nf = str(bridge.normal_form(root / "Lib.antt", probe, "sample"))
    return _decode_antt_ints(nf, len(expressions))


def _load_runtime_module(
    tmp_path: Path, name: str, source: str, monkeypatch: pytest.MonkeyPatch
) -> Any:
    """Import a verified module with PYRATTLE_VERIFY_ON_IMPORT=0 and full @verified shield."""
    path = tmp_path / f"{name}.py"
    path.write_text(source, encoding="utf-8")
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", "0")
    pyrattle_verify._shield_module.cache_clear()
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    try:
        spec.loader.exec_module(mod)
    finally:
        sys.modules.pop(name, None)
    return mod


def _batch_antt_report(source: str) -> tuple[dict[str, set[str]], dict[str, dict[str, Any]]]:
    """Lower a module to standalone AnTT and return (fn -> goal names, goal -> decl report)."""
    functions = prepare(ast.parse(source))
    text, _count, _checked = standalone_module(functions)

    fn_goals: dict[str, set[str]] = {}
    current_fn: str | None = None
    for block in text.split("\n\n"):
        fn_match = _FOR_FN_RE.search(block)
        if fn_match is not None:
            current_fn = str(fn_match.group(1))
        if current_fn is not None:
            goals = set(_GOAL_NAME_RE.findall(block))
            if goals:
                fn_goals.setdefault(current_fn, set()).update(goals)

    bridge, lib = engine()
    with TemporaryDirectory(prefix="pyrattle-fuzz-rep-") as folder:
        root = Path(folder)
        config = {
            "name": "checks",
            "src": ".",
            "native-extensions": ["nat"],
            "mounts": {"std": str(lib), "native": str(lib / "native")},
        }
        (root / "antt-project.json").write_text(json.dumps(config), encoding="utf-8")
        (root / "Lib.antt").write_text(text, encoding="utf-8")
        raw = json.loads(bridge.report(root / "Lib.antt", text))
    decls = {row["name"]: row for row in raw["declarations"]}
    return fn_goals, decls


# ---------------------------------------------------------------------------
# 1. Exact AnTT `run` normal-form evaluation vs CPython
# ---------------------------------------------------------------------------


def _build_exact_eval_suite(seed: int) -> tuple[str, list[tuple[str, str, list[tuple[Any, ...]]]]]:
    """Generate randomized valid scalar/divmod/builtin/branch/loop/Decimal functions."""
    rng = random.Random(seed)
    lines = [
        "from decimal import Decimal",
        "from typing import Annotated",
        "from pydantic import Field",
        "from pyrattle_verify import decreases, ensures, invariant, requires, verified",
        "",
    ]
    cases: list[tuple[str, str, list[tuple[Any, ...]]]] = []
    idx = 0

    # A. Floor division and modulo across negative, zero and positive dividends
    for _ in range(6):
        name = f"fuzz_divmod_{idx}"
        idx += 1
        offset = rng.randint(-9, 9)
        scale = rng.randint(1, 5)
        use_mod = rng.choice([True, False])
        expr = f"({scale} * a + {offset}) % b" if use_mod else f"({scale} * a + {offset}) // b"
        post = (
            f"0 <= result < b and (({scale} * a + {offset}) // b) * b + result == {scale} * a + {offset}"
            if use_mod
            else f"result * b + ({scale} * a + {offset}) % b == {scale} * a + {offset}"
        )
        lines.append(
            f"@verified\n"
            f"@requires(lambda b: b > 0)\n"
            f"@ensures(lambda a, b, result: {post})\n"
            f"def {name}(a: int, b: int) -> int:\n"
            f"    return {expr}\n"
        )
        vectors: list[tuple[Any, ...]] = [
            (-17, 5),
            (-6, 3),
            (-1, 2),
            (0, 1),
            (7, 4),
            (rng.randint(-40, 40), rng.randint(1, 9)),
        ]
        cases.append((name, "int", vectors))

    # B. Signed branches, min/max/abs and compound boolean predicates
    ops = ["<", "<=", "==", "!=", ">=", ">"]
    for _ in range(6):
        name = f"fuzz_branch_{idx}"
        idx += 1
        cmp1 = rng.choice(ops)
        cmp2 = rng.choice(ops)
        join = rng.choice(["and", "or"])
        c1 = rng.randint(-7, 7)
        c2 = rng.randint(-7, 7)
        c3 = rng.randint(1, 4)
        lines.append(
            f"@verified\n"
            f"@ensures(lambda result: result >= 0)\n"
            f"def {name}(x: int, y: int) -> int:\n"
            f"    z = x - y + {c1}\n"
            f"    if x {cmp1} y {join} z {cmp2} {c2}:\n"
            f"        return abs(z) + max(0, x - y)\n"
            f"    return min(abs(x), abs(y)) + {c3}\n"
        )
        vectors = [
            (-5, -5),
            (-5, 3),
            (3, -5),
            (0, 0),
            (rng.randint(-20, 20), rng.randint(-20, 20)),
        ]
        cases.append((name, "int", vectors))

    # C. Bounded `while` loops with explicit invariants and decreasing ranks
    for _ in range(4):
        name = f"fuzz_loop_{idx}"
        idx += 1
        step = rng.randint(1, 4)
        init = rng.randint(-5, 5)
        lines.append(
            f"@verified\n"
            f"@requires(lambda n: n >= 0)\n"
            f"@ensures(lambda n, result: result == {init} + {step} * n)\n"
            f"def {name}(n: int) -> int:\n"
            f"    acc = {init}\n"
            f"    rem = n\n"
            f"    while rem > 0:\n"
            f"        invariant(rem >= 0 and acc + {step} * rem == {init} + {step} * n)\n"
            f"        decreases(rem)\n"
            f"        acc = acc + {step}\n"
            f"        rem = rem - 1\n"
            f"    return acc\n"
        )
        vectors = [(0,), (1,), (4,), (rng.randint(2, 9),)]
        cases.append((name, "int", vectors))

    # D. Layer 2 fixed-scale Decimal arithmetic & cent splits (AnTT projects to minor units)
    for _ in range(4):
        name = f"fuzz_decimal_{idx}"
        idx += 1
        fee_cents = rng.randint(0, 50)
        fee_str = f"{fee_cents // 100}.{fee_cents % 100:02d}"
        lines.append(
            f"@verified\n"
            f'@requires(lambda amount, discount: Decimal("0.00") <= discount <= amount)\n'
            f'@requires(lambda amount: amount <= Decimal("1000000.00"))\n'
            f"@ensures(lambda amount, discount, result: result + discount == amount + Decimal(\"{fee_str}\"))\n"
            f"def {name}(\n"
            f"    amount: Annotated[Decimal, Field(decimal_places=2)],\n"
            f"    discount: Annotated[Decimal, Field(decimal_places=2)],\n"
            f") -> Annotated[Decimal, Field(decimal_places=2, ge=0)]:\n"
            f'    return amount - discount + Decimal("{fee_str}")\n'
        )
        vectors = [
            (Decimal("0.00"), Decimal("0.00")),
            (Decimal("12.34"), Decimal("5.67")),
            (Decimal("99.99"), Decimal("99.99")),
            (
                Decimal(f"{rng.randint(50, 500)}.{rng.randint(0, 99):02d}"),
                Decimal(f"{rng.randint(0, 49)}.{rng.randint(0, 99):02d}"),
            ),
        ]
        cases.append((name, "decimal2", vectors))

    return "\n".join(lines), cases


def test_antt_normal_form_matches_cpython_across_random_programs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Every emitted AnTT `run` term must normalize to the exact CPython value."""
    source, cases = _build_exact_eval_suite(seed=20261221)
    proof_path = tmp_path / "exact_eval.antt"
    report, _ = check_source(source, proof_path, wp_only=True, z3_mode="off")
    assert report["ty"] == "passed" and report["ruff"] == "passed", report
    assert report["status"] == "proven", report
    assert set(report["wp_checked"]) == {name for name, _, _ in cases}, report

    antt_text = proof_path.read_text(encoding="utf-8")
    run_name, programs = _extract_run_and_programs(antt_text)
    mod = _load_runtime_module(tmp_path, "fuzz_exact_eval_mod", source, monkeypatch)

    antt_calls: list[str] = []
    expected_ints: list[int] = []
    labels: list[str] = []

    for fn_name, kind, vectors in cases:
        assert fn_name in programs, f"Missing AnTT program symbol for {fn_name}"
        prog = programs[fn_name]
        py_fn = getattr(mod, fn_name)
        for args in vectors:
            py_result = py_fn(*args)
            if kind == "decimal2":
                antt_args = [
                    _antt_int(int(arg * 100)) if isinstance(arg, Decimal) else _antt_int(int(arg))
                    for arg in args
                ]
                expected_ints.append(int(py_result * 100))
            else:
                antt_args = [_antt_int(int(arg)) for arg in args]
                expected_ints.append(int(py_result))
            antt_calls.append(f"({run_name} ({prog} {' '.join(antt_args)}))")
            labels.append(f"{fn_name}{args!r}")

    actual_ints = _eval_antt_batch(antt_text, antt_calls)
    for label, expected, actual in zip(labels, expected_ints, actual_ints, strict=True):
        assert actual == expected, (
            f"AnTT vs CPython value mismatch on {label}: AnTT={actual}, CPython={expected}"
        )


# ---------------------------------------------------------------------------
# 2. End-to-end soundness fuzzing on proven batches across all risky domains
# ---------------------------------------------------------------------------


def _build_collections_and_layer2_suite(seed: int) -> tuple[str, list[str]]:
    """Build a diverse valid batch covering lists, dicts, sets, dates, enums, str, bytes, None."""
    rng = random.Random(seed)
    lines = [
        "from datetime import date, timedelta",
        "from enum import StrEnum",
        "from pyrattle_verify import ensures, requires, verified",
        "",
        "class Stage(StrEnum):",
        '    NEW = "new"',
        '    ACTIVE = "active"',
        '    DONE = "done"',
        "",
    ]
    names: list[str] = []

    # 1. Lists: negative indices, aliasing, writes, append, pop, sum, all, any
    for i in range(4):
        name = f"fuzz_list_neg_write_{i}"
        delta = rng.randint(-5, 5)
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@requires(lambda xs: len(xs) >= 2)\n"
            f"@ensures(lambda xs, old_xs, result: result == xs[-1] and result == old_xs[0] + {delta})\n"
            f"@ensures(lambda xs, old_xs: len(xs) == len(old_xs))\n"
            f"def {name}(xs: list[int]) -> int:\n"
            f"    alias = xs\n"
            f"    alias[-1] = xs[0] + {delta}\n"
            f"    return xs[-1]\n"
        )

    for i in range(3):
        name = f"fuzz_list_append_sum_{i}"
        bias = rng.randint(-4, 4)
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@ensures(lambda xs, old_xs, v, result: result == sum(old_xs) + v + {bias})\n"
            f"@ensures(lambda xs, result: result == sum(xs) and len(xs) >= 1)\n"
            f"def {name}(xs: list[int], v: int) -> int:\n"
            f"    xs.append(v + {bias})\n"
            f"    return sum(xs)\n"
        )

    for i in range(3):
        name = f"fuzz_list_pop_all_{i}"
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@requires(lambda xs: len(xs) > 0 and all(x >= 0 for x in xs))\n"
            f"@ensures(lambda xs, old_xs, result: len(xs) == len(old_xs) - 1 and result >= 0)\n"
            f"def {name}(xs: list[int]) -> int:\n"
            f"    return xs.pop()\n"
        )

    # 2. Dicts and sets (string and int keys, defaults, membership, updates)
    for i in range(4):
        name = f"fuzz_dict_lookup_write_{i}"
        default_val = rng.randint(-3, 5)
        step = rng.randint(1, 4)
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@ensures(lambda d, old_d, k, result: result == d[k] and result == old_d.get(k, {default_val}) + {step})\n"
            f"def {name}(d: dict[str, int], k: str) -> int:\n"
            f"    base = d.get(k, {default_val})\n"
            f"    d[k] = base + {step}\n"
            f"    return d[k]\n"
        )

    for i in range(3):
        name = f"fuzz_set_move_{i}"
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@ensures(lambda src, dst, old_dst, k: k not in src and k in dst and old_dst <= dst)\n"
            f"@ensures(lambda result: result == 1)\n"
            f"def {name}(src: set[int], dst: set[int], k: int) -> int:\n"
            f"    src.discard(k)\n"
            f"    dst.add(k)\n"
            f"    return 1\n"
        )

    # 3. Optional `int | None`
    for i in range(3):
        name = f"fuzz_optional_{i}"
        fallback = rng.randint(0, 10)
        offset = rng.randint(-3, 5)
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@ensures(lambda x, result: x is not None or result == {fallback})\n"
            f"@ensures(lambda x, result: x is None or result == x + {offset})\n"
            f"def {name}(x: int | None) -> int:\n"
            f"    if x is None:\n"
            f"        return {fallback}\n"
            f"    return x + {offset}\n"
        )

    # 4. Dates + timedelta, StrEnum + match, str/bytes length & equality
    for i in range(3):
        name = f"fuzz_date_shift_{i}"
        names.append(name)
        lines.append(
            f"@verified\n"
            f"@requires(lambda d, days: 0 <= days <= (date.max - d).days)\n"
            f"@ensures(lambda d, days, result: result >= d and (result - d).days == days)\n"
            f"def {name}(d: date, days: int) -> date:\n"
            f"    return d + timedelta(days=days)\n"
        )

    names.append("fuzz_enum_step")
    lines.append(
        "@verified\n"
        "@ensures(lambda s, result: (s == Stage.NEW and result == Stage.ACTIVE) "
        "or (s == Stage.ACTIVE and result == Stage.DONE) "
        "or (s == Stage.DONE and result == Stage.DONE))\n"
        "def fuzz_enum_step(s: Stage) -> Stage:\n"
        "    match s:\n"
        "        case Stage.NEW:\n"
        "            return Stage.ACTIVE\n"
        "        case Stage.ACTIVE:\n"
        "            return Stage.DONE\n"
        "        case Stage.DONE:\n"
        "            return Stage.DONE\n"
    )

    names.append("fuzz_str_bytes_len")
    lines.append(
        "@verified\n"
        "@ensures(lambda a, b, result: result == (len(a) == len(b) and a == b))\n"
        "def fuzz_str_bytes_len(a: str, b: str) -> bool:\n"
        "    return len(a) == len(b) and a == b\n"
    )

    names.append("fuzz_bytes_exact")
    lines.append(
        "@verified\n"
        "@ensures(lambda raw, result: result == (len(raw) == 0))\n"
        "def fuzz_bytes_exact(raw: bytes) -> bool:\n"
        "    return len(raw) == 0\n"
    )

    return "\n".join(lines), names


def test_proven_collections_and_layer2_never_fail_in_cpython(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Prove a multi-domain batch with full `check_source`, then fuzz every function in CPython."""
    source, names = _build_collections_and_layer2_suite(seed=4242)
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["ty"] == "passed" and report["ruff"] == "passed", report
    assert report["status"] == "proven", report
    assert set(report["wp_checked"]) == set(names), report

    mod = _load_runtime_module(tmp_path, "fuzz_collections_l2_mod", source, monkeypatch)
    rng = random.Random(4242)
    edge_ints = [-(2**128), -1000, -7, -1, 0, 1, 7, 1000, 2**128]
    edge_strs = ["", "a", "é", "🚀", "key_0", "x\x00y"]

    # Exercise list negative-index/alias writes
    for i in range(4):
        fn = getattr(mod, f"fuzz_list_neg_write_{i}")
        for length in (2, 3, 7):
            for _ in range(8):
                xs = [rng.choice(edge_ints) for _ in range(length)]
                fn(xs)

    # Exercise list append + sum
    for i in range(3):
        fn = getattr(mod, f"fuzz_list_append_sum_{i}")
        for xs in ([], [0], [-1, 1], [-(2**64), 2**64, -5]):
            for v in (-10, 0, 10, 2**64):
                fn(list(xs), v)

    # Exercise list pop + all >= 0
    for i in range(3):
        fn = getattr(mod, f"fuzz_list_pop_all_{i}")
        for xs in ([0], [0, 1, 2**64], [5, 0, 9, 12]):
            fn(list(xs))

    # Exercise dict lookup/write
    for i in range(4):
        fn = getattr(mod, f"fuzz_dict_lookup_write_{i}")
        for k in edge_strs:
            fn({}, k)
            fn({k: rng.choice(edge_ints), "other": 5}, k)

    # Exercise set move (disjoint mutable sets)
    for i in range(3):
        fn = getattr(mod, f"fuzz_set_move_{i}")
        for k in (-1, 0, 1, 999):
            fn({k, 42}, {10}, k)
            fn(set(), {k}, k)

    # Exercise optional int | None
    for i in range(3):
        fn = getattr(mod, f"fuzz_optional_{i}")
        for val in (None, *edge_ints):
            fn(val)

    # Exercise date + timedelta at calendar edges
    edge_dates = [date.min, date(2000, 2, 29), date(2026, 12, 21), date.max - timedelta(days=1), date.max]
    for i in range(3):
        fn = getattr(mod, f"fuzz_date_shift_{i}")
        for d in edge_dates:
            max_days = (date.max - d).days
            for delta in sorted({0, min(1, max_days), min(365, max_days), max_days}):
                fn(d, delta)

    # Exercise StrEnum, str (with unicode code points), bytes (including leading NULs)
    for stage in mod.Stage:
        mod.fuzz_enum_step(stage)
    for a in edge_strs:
        for b in edge_strs:
            mod.fuzz_str_bytes_len(a, b)
    for raw in (b"", b"\x00", b"\x00\x01", b"abc"):
        mod.fuzz_bytes_exact(raw)


def test_proven_try_except_protocol_cleanup_matches_cpython(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Generate randomized try/except + with Protocol cleanup functions and verify both exits."""
    rng = random.Random(777)
    lines = [
        "from contextlib import AbstractContextManager",
        "from typing import Protocol",
        "from pyrattle_verify import context, ensures, requires, verified",
        "",
        "class Abort(Exception):",
        "    pass",
        "",
        "class Tx(Protocol):",
        "    tx_open: int",
        "    committed: int",
        "",
        "    @requires(lambda self: self.tx_open == 0)",
        "    @ensures(lambda self, old_self: self.tx_open == 1 and self.committed == old_self.committed)",
        "    def begin(self) -> None: ...",
        "",
        "    @requires(lambda self: self.tx_open == 1)",
        "    @ensures(lambda self, old_self: self.tx_open == 0 and self.committed == old_self.committed + 1)",
        "    def commit(self) -> None: ...",
        "",
        "    @requires(lambda self: self.tx_open == 1)",
        "    @ensures(lambda self, old_self: self.tx_open == 0 and self.committed == old_self.committed)",
        "    def rollback(self) -> None: ...",
        "",
        '    @context(enter="begin", commit="commit", rollback="rollback")',
        "    def transaction(self) -> AbstractContextManager[None]: ...",
        "",
    ]
    thresholds: list[tuple[str, int]] = []
    for i in range(6):
        name = f"fuzz_tx_{i}"
        threshold = rng.randint(-5, 10)
        thresholds.append((name, threshold))
        if i % 2 == 0:
            lines.append(
                f"@verified\n"
                f"@requires(lambda db: db.tx_open == 0)\n"
                f"@ensures(lambda db, old_db, result: db.tx_open == 0 and db.committed == old_db.committed + result)\n"
                f"def {name}(db: Tx, amount: int) -> int:\n"
                f"    db.begin()\n"
                f"    try:\n"
                f"        if amount <= {threshold}:\n"
                f'            raise Abort("below threshold")\n'
                f"    except Abort:\n"
                f"        db.rollback()\n"
                f"        return 0\n"
                f"    db.commit()\n"
                f"    return 1\n"
            )
        else:
            lines.append(
                f"@verified\n"
                f"@requires(lambda db: db.tx_open == 0)\n"
                f"@ensures(lambda db, old_db, result: db.tx_open == 0 and db.committed == old_db.committed + result)\n"
                f"def {name}(db: Tx, amount: int) -> int:\n"
                f"    with db.transaction():\n"
                f"        if amount <= {threshold}:\n"
                f'            raise Abort("below threshold")\n'
                f"    return 1\n"
            )

    source = "\n".join(lines)
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["ty"] == "passed" and report["ruff"] == "passed", report
    assert report["status"] == "proven", report
    assert set(report["wp_checked"]) == {name for name, _ in thresholds}, report

    mod = _load_runtime_module(tmp_path, "fuzz_tx_mod", source, monkeypatch)

    class LiveTx:
        def __init__(self, committed: int = 0) -> None:
            self.tx_open = 0
            self.committed = committed

        def begin(self) -> None:
            self.tx_open = 1

        def commit(self) -> None:
            self.tx_open = 0
            self.committed += 1

        def rollback(self) -> None:
            self.tx_open = 0

        @contextmanager
        def transaction(self) -> Generator[None]:
            self.begin()
            try:
                yield
            except BaseException:
                self.rollback()
                raise
            else:
                self.commit()

    for idx, (name, threshold) in enumerate(thresholds):
        fn = getattr(mod, name)
        for amount in (threshold - 5, threshold, threshold + 1, threshold + 10):
            db = LiveTx(committed=3)
            if idx % 2 == 1 and amount <= threshold:
                with pytest.raises(mod.Abort):
                    fn(db, amount)
                assert db.tx_open == 0
                assert db.committed == 3
            else:
                out = fn(db, amount)
                expected = 0 if amount <= threshold else 1
                assert out == expected
                assert db.tx_open == 0
                assert db.committed == 3 + expected

    # Dropping rollback must fail in both CPython (runtime @ensures) and AnTT.
    broken_tx = source.replace("        db.rollback()\n", "", 1)
    assert broken_tx != source
    broken_mod = _load_runtime_module(tmp_path, "fuzz_tx_broken_mod", broken_tx, monkeypatch)
    first_name, first_threshold = thresholds[0]
    with pytest.raises(ContractError, match="failed its postcondition"):
        getattr(broken_mod, first_name)(LiveTx(committed=3), first_threshold - 1)
    fn_goals, decls = _batch_antt_report(broken_tx)
    assert any(
        decls[g]["status"] != "admitted" for g in fn_goals[first_name]
    ), f"AnTT must reject {first_name} after dropping rollback"


# ---------------------------------------------------------------------------
# 3. Anti-unsoundness fuzzing: CPython finds a counterexample => AnTT MUST reject
# ---------------------------------------------------------------------------


def _cpython_finds_bug(fn: Any, inputs: list[tuple[Any, ...]]) -> bool:
    """Return True iff CPython observes a postcondition failure or unmodeled crash."""
    for raw_args in inputs:
        # Clone mutable containers so each trial is independent.
        args = tuple(
            arg.copy() if isinstance(arg, (list, dict, set)) else arg for arg in raw_args
        )
        try:
            fn(*args)
        except ContractError as exc:
            if "failed its postcondition" in str(exc):
                return True
            # Input violated @requires; not a valid counterexample.
            continue
        except (
            ZeroDivisionError,
            IndexError,
            KeyError,
            OverflowError,
            ValueError,
            TypeError,
        ):
            return True
    return False


def _build_negative_soundness_corpus(
    seed: int,
) -> tuple[str, list[tuple[str, list[tuple[Any, ...]]]]]:
    """Generate subtly broken functions across every major PyRattle fragment."""
    rng = random.Random(seed)
    lines = [
        "from datetime import date, timedelta",
        "from decimal import Decimal",
        "from enum import StrEnum",
        "from typing import Annotated",
        "from pydantic import Field",
        "from pyrattle_verify import decreases, ensures, invariant, requires, verified",
        "",
        "class BadStage(StrEnum):",
        '    NEW = "new"',
        '    ACTIVE = "active"',
        '    DONE = "done"',
        "",
    ]
    cases: list[tuple[str, list[tuple[Any, ...]]]] = []

    # 1. Negative dividend // / % sign & off-by-one bugs (classic lowering traps)
    for i in range(4):
        name = f"bad_divmod_{i}"
        wrong_shift = rng.choice([-1, 1])
        if i == 0:
            # Missing b > 0 guard -> ZeroDivisionError or negative remainder
            lines.append(
                f"@verified\n"
                f"@ensures(lambda a, b, result: 0 <= a % b < b)\n"
                f"def {name}(a: int, b: int) -> int:\n"
                f"    return a // b\n"
            )
            probes = [(5, 0), (-5, -2), (7, 3)]
        elif i == 1:
            # Truncation-style assumption fails on negative a: a // b >= 0 when a < 0
            lines.append(
                f"@verified\n"
                f"@requires(lambda b: b > 0)\n"
                f"@ensures(lambda result: result >= 0)\n"
                f"def {name}(a: int, b: int) -> int:\n"
                f"    return a // b\n"
            )
            probes = [(-1, 2), (-7, 3), (0, 1)]
        else:
            lines.append(
                f"@verified\n"
                f"@requires(lambda b: b > 0)\n"
                f"@ensures(lambda a, b, result: result * b + a % b == a)\n"
                f"def {name}(a: int, b: int) -> int:\n"
                f"    return a // b + {wrong_shift}\n"
            )
            probes = [(-7, 3), (0, 2), (5, 2)]
        cases.append((name, probes))

    # 2. Signed branches / min / max / abs subtle bugs
    for i in range(4):
        name = f"bad_scalar_{i}"
        if i == 0:
            # abs(a - b) claimed strictly positive (fails when a == b)
            lines.append(
                f"@verified\n"
                f"@ensures(lambda result: result > 0)\n"
                f"def {name}(a: int, b: int) -> int:\n"
                f"    return abs(a - b)\n"
            )
            probes = [(3, 3), (-1, -1), (0, 5)]
        elif i == 1:
            # Swapped min/max clamp without low <= high
            lines.append(
                f"@verified\n"
                f"@ensures(lambda x, low, high, result: low <= result <= high)\n"
                f"def {name}(x: int, low: int, high: int) -> int:\n"
                f"    return min(high, max(low, x))\n"
            )
            probes = [(0, 5, 2), (10, 1, 0)]
        else:
            off = rng.choice([1, -1])
            lines.append(
                f"@verified\n"
                f"@requires(lambda x: x >= 0)\n"
                f"@ensures(lambda x, result: result == x)\n"
                f"def {name}(x: int) -> int:\n"
                f"    if x == 0:\n"
                f"        return {off}\n"
                f"    return x\n"
            )
            probes = [(0,), (1,), (5,)]
        cases.append((name, probes))

    # 3. While loop off-by-one exit condition
    for i in range(2):
        name = f"bad_loop_{i}"
        lines.append(
            f"@verified\n"
            f"@requires(lambda n: n >= 0)\n"
            f"@ensures(lambda n, result: result == n)\n"
            f"def {name}(n: int) -> int:\n"
            f"    acc = 0\n"
            f"    rem = n\n"
            f"    while rem > 1:\n"
            f"        invariant(rem >= 0 and acc + rem == n)\n"
            f"        decreases(rem)\n"
            f"        acc = acc + 1\n"
            f"        rem = rem - 1\n"
            f"    return acc\n"
        )
        cases.append((name, [(0,), (1,), (3,)]))

    # 4. Decimal cent off-by-one & missing lower bound
    for i in range(2):
        name = f"bad_decimal_{i}"
        if i == 0:
            lines.append(
                f"@verified\n"
                f'@requires(lambda amount, discount: Decimal("0.00") <= discount <= amount)\n'
                f"@ensures(lambda amount, discount, result: result + discount == amount)\n"
                f"def {name}(\n"
                f"    amount: Annotated[Decimal, Field(decimal_places=2)],\n"
                f"    discount: Annotated[Decimal, Field(decimal_places=2)],\n"
                f") -> Annotated[Decimal, Field(decimal_places=2)]:\n"
                f'    return amount - discount - Decimal("0.01")\n'
            )
            probes = [(Decimal("10.00"), Decimal("2.00"))]
        else:
            # Missing discount <= amount -> violates ge=0 return bound
            lines.append(
                f"@verified\n"
                f'@requires(lambda discount: discount >= Decimal("0.00"))\n'
                f"@ensures(lambda result: result >= Decimal(\"0.00\"))\n"
                f"def {name}(\n"
                f"    amount: Annotated[Decimal, Field(decimal_places=2, ge=0)],\n"
                f"    discount: Annotated[Decimal, Field(decimal_places=2, ge=0)],\n"
                f") -> Annotated[Decimal, Field(decimal_places=2)]:\n"
                f"    return amount - discount\n"
            )
            probes = [(Decimal("1.00"), Decimal("2.00"))]
        cases.append((name, probes))

    # 5. Date overflow when missing (date.max - d).days guard
    lines.append(
        "@verified\n"
        "@requires(lambda days: days >= 0)\n"
        "@ensures(lambda d, result: result >= d)\n"
        "def bad_date_overflow(d: date, days: int) -> date:\n"
        "    return d + timedelta(days=days)\n"
    )
    cases.append(("bad_date_overflow", [(date.max, 1)]))

    # 6. List out-of-bounds negative index, alias confusion, wrong append sum
    lines.append(
        "@verified\n"
        "@requires(lambda xs: len(xs) >= 1)\n"
        "@ensures(lambda xs, result: result == xs[0])\n"
        "def bad_list_neg_oob(xs: list[int]) -> int:\n"
        "    return xs[-2]\n"
    )
    cases.append(("bad_list_neg_oob", [([42],)]))

    lines.append(
        "@verified\n"
        "@ensures(lambda old_xs, v, result: result == sum(old_xs) + v)\n"
        "def bad_list_append_sum(xs: list[int], v: int) -> int:\n"
        "    xs.append(v + 1)\n"
        "    return sum(xs)\n"
    )
    cases.append(("bad_list_append_sum", [([1, 2], 3)]))

    # 7. Dict unguarded lookup & wrong default, Set unguarded remove & swapped discard/add
    lines.append(
        "@verified\n"
        "@ensures(lambda d, k, result: result == d.get(k, 0))\n"
        "def bad_dict_unguarded(d: dict[str, int], k: str) -> int:\n"
        "    return d[k]\n"
    )
    cases.append(("bad_dict_unguarded", [({}, "missing")]))

    lines.append(
        "@verified\n"
        "@ensures(lambda d, k, result: result == d.get(k, 0))\n"
        "def bad_dict_default(d: dict[str, int], k: str) -> int:\n"
        "    return d.get(k, 1)\n"
    )
    cases.append(("bad_dict_default", [({}, "missing")]))

    lines.append(
        "@verified\n"
        "@ensures(lambda s, k: k not in s)\n"
        "@ensures(lambda result: result == 0)\n"
        "def bad_set_unguarded_remove(s: set[int], k: int) -> int:\n"
        "    s.remove(k)\n"
        "    return 0\n"
    )
    cases.append(("bad_set_unguarded_remove", [(set(), 1)]))

    lines.append(
        "@verified\n"
        "@ensures(lambda s, k: k in s)\n"
        "@ensures(lambda result: result == 0)\n"
        "def bad_set_swapped(s: set[int], k: int) -> int:\n"
        "    s.discard(k)\n"
        "    return 0\n"
    )
    cases.append(("bad_set_swapped", [({1}, 1)]))

    # 8. Optional None branch mismatch, unguarded optional payload reads in ensures,
    #    StrEnum wrong transition, str/bytes length off-by-one
    lines.append(
        "@verified\n"
        "@ensures(lambda x, result: x is not None or result == 0)\n"
        "@ensures(lambda x, result: x is None or result == x)\n"
        "def bad_optional_none(x: int | None) -> int:\n"
        "    if x is None:\n"
        "        return 1\n"
        "    return x\n"
    )
    cases.append(("bad_optional_none", [(None,), (5,)]))

    lines.append(
        "@verified\n"
        "@requires(lambda requested: requested >= 0)\n"
        "@ensures(lambda total, result: result == 0 or total == 0)\n"
        "def bad_optional_unguarded_eq(total: int | None, requested: int) -> int:\n"
        "    if total is None:\n"
        "        return requested\n"
        "    return 0\n"
    )
    cases.append(("bad_optional_unguarded_eq", [(None, 5), (0, 5)]))

    lines.append(
        "@verified\n"
        "@ensures(lambda x, result: result <= 0 or x == 0)\n"
        "def bad_optional_unguarded_le(x: int | None) -> int:\n"
        "    if x is not None:\n"
        "        return 0\n"
        "    return 5\n"
    )
    cases.append(("bad_optional_unguarded_le", [(None,), (3,)]))

    lines.append(
        "@verified\n"
        "@ensures(lambda s, result: (s == BadStage.NEW and result == BadStage.ACTIVE) "
        "or (s == BadStage.ACTIVE and result == BadStage.DONE) "
        "or (s == BadStage.DONE and result == BadStage.DONE))\n"
        "def bad_enum_transition(s: BadStage) -> BadStage:\n"
        "    match s:\n"
        "        case BadStage.NEW:\n"
        "            return BadStage.DONE\n"
        "        case BadStage.ACTIVE:\n"
        "            return BadStage.DONE\n"
        "        case BadStage.DONE:\n"
        "            return BadStage.DONE\n"
    )
    cases.append(("bad_enum_transition", [("__BAD_STAGE_NEW__",)]))

    lines.append(
        "@verified\n"
        "@ensures(lambda a, result: result == (len(a) > 0))\n"
        "def bad_str_nonempty(a: str) -> bool:\n"
        "    return len(a) >= 0\n"
    )
    cases.append(("bad_str_nonempty", [("",), ("x",)]))

    lines.append(
        "@verified\n"
        "@ensures(lambda raw, result: result == (len(raw) == 0))\n"
        "def bad_bytes_empty(raw: bytes) -> bool:\n"
        "    return len(raw) <= 1\n"
    )
    cases.append(("bad_bytes_empty", [(b"\x00",), (b"",)]))

    return "\n".join(lines), cases


def test_cpython_counterexamples_are_never_admitted_by_antt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Every program refuted by a real CPython counterexample MUST be rejected by AnTT."""
    source, cases = _build_negative_soundness_corpus(seed=9999)
    mod = _load_runtime_module(tmp_path, "fuzz_negative_oracle_mod", source, monkeypatch)

    # Step 1: Confirm every generated mutant is genuinely broken in real CPython.
    for fn_name, raw_probes in cases:
        fn = getattr(mod, fn_name)
        probes = [
            tuple(mod.BadStage.NEW if arg == "__BAD_STAGE_NEW__" else arg for arg in args)
            for args in raw_probes
        ]
        assert _cpython_finds_bug(fn, probes), (
            f"Oracle check failed: {fn_name} did not fail on CPython probes {probes!r}"
        )

    # Step 2: Check every CPython-refuted function in ONE batched AnTT kernel run.
    fn_goals, decls = _batch_antt_report(source)
    false_proofs: list[str] = []
    for fn_name, _ in cases:
        goals = fn_goals.get(fn_name, set())
        assert goals, f"No AnTT declarations emitted for {fn_name}"
        if all(
            decls[g]["status"] == "admitted" and decls[g]["kernel_checked"] is True
            for g in goals
        ):
            false_proofs.append(fn_name)

    assert not false_proofs, (
        f"SOUNDNESS BUG! AnTT admitted functions refuted by CPython: {false_proofs}"
    )
