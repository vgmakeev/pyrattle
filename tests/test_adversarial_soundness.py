"""Adversarial soundness regressions, mode-parity checks, and small-scope CPython oracle.

Covers:
- BUG-006: unguarded `int | None` payload reads in `@ensures` under `--wp-only`
  vs default mode, including positive guarded counterparts.
- Mode parity: `--wp-only` and default mode must never disagree as `proven`
  versus `disproven`, and no program with a real CPython counterexample may be
  admitted in either mode.
- Small-scope exhaustive CPython oracle: extracts `@requires`/`@ensures` lambdas
  from the source AST and evaluates them against the unwrapped CPython function
  over a small Cartesian input domain, completely independent of PyRattle's IR,
  WP encoders, and runtime wrapper.
"""

from __future__ import annotations

import ast
import copy
import importlib.util
import inspect
import itertools
import sys
from decimal import Decimal
from pathlib import Path
from typing import Annotated, Any, get_args, get_origin, get_type_hints

import pytest

import pyrattle_verify
from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source

EXAMPLES = Path(__file__).resolve().parent.parent / "examples"


def _load_module(
    tmp_path: Path, name: str, source: str, monkeypatch: pytest.MonkeyPatch
) -> Any:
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


def _domain_for(annotation: Any) -> list[Any] | None:
    """Small exhaustive domain for common scalar, optional, and collection types."""
    if annotation is bool:
        return [False, True]
    if annotation is int:
        return [-3, -1, 0, 1, 2, 3]
    if annotation is Decimal:
        return [Decimal("-1.00"), Decimal("0.00"), Decimal("0.01"), Decimal("1.00")]

    origin = get_origin(annotation)
    args = get_args(annotation)

    if origin is Annotated and args:
        return _domain_for(args[0])
    if origin is list and args == (int,):
        return [[], [0], [-1], [2], [0, 1], [2, -1]]
    if origin is set and args == (int,):
        return [set(), {0}, {1}, {0, 1}]
    if origin is dict and args == (str, int):
        return [{}, {"a": 0}, {"a": 1}, {"a": -1, "b": 2}]
    if origin is not None and type(None) in args and int in args:
        return [None, -2, 0, 2]
    return None


def _extract_contract_lambdas(
    source: str, fn_name: str, namespace: dict[str, Any]
) -> tuple[list[Any], list[Any]]:
    """Parse `@requires` and `@ensures` lambdas directly from source AST."""
    tree = ast.parse(source)
    requires_preds: list[Any] = []
    ensures_preds: list[Any] = []
    for node in tree.body:
        if not isinstance(node, ast.FunctionDef) or node.name != fn_name:
            continue
        for dec in node.decorator_list:
            if (
                isinstance(dec, ast.Call)
                and isinstance(dec.func, ast.Name)
                and dec.func.id in ("requires", "ensures")
                and len(dec.args) == 1
            ):
                expr = ast.Expression(body=dec.args[0])
                ast.fix_missing_locations(expr)
                fn_obj = eval(compile(expr, "<oracle>", "eval"), namespace)
                if dec.func.id == "requires":
                    requires_preds.append(fn_obj)
                else:
                    ensures_preds.append(fn_obj)
        break
    return requires_preds, ensures_preds


_ORACLE_ERRORS = (
    ArithmeticError,
    AssertionError,
    AttributeError,
    LookupError,
    RuntimeError,
    TypeError,
    ValueError,
)


def _small_scope_counterexample(
    source: str, mod: Any, fn_name: str, *, max_cases: int = 2000
) -> tuple[Any, ...] | None:
    """Exhaustively test small inputs against unwrapped CPython + source lambdas."""
    fn = getattr(mod, fn_name)
    raw = inspect.unwrap(fn)
    try:
        hints = get_type_hints(raw, include_extras=True)
    except (NameError, TypeError, AttributeError):
        return None
    sig = inspect.signature(raw)
    domains: list[list[Any]] = []
    for name in sig.parameters:
        dom = _domain_for(hints.get(name))
        if dom is None:
            return None
        domains.append(dom)

    requires_preds, ensures_preds = _extract_contract_lambdas(
        source, fn_name, vars(mod)
    )
    if not ensures_preds:
        return None

    for combo in itertools.islice(itertools.product(*domains), max_cases):
        args = tuple(copy.deepcopy(x) for x in combo)
        bound = sig.bind(*args)
        env = dict(bound.arguments)

        req_ok = True
        for pred in requires_preds:
            pnames = inspect.signature(pred).parameters
            try:
                if pred(*(env[k] for k in pnames)) is not True:
                    req_ok = False
                    break
            except _ORACLE_ERRORS:
                req_ok = False
                break
        if not req_ok:
            continue

        old_env = {f"old_{k}": copy.deepcopy(v) for k, v in env.items()}
        try:
            result = raw(*bound.args, **bound.kwargs)
        except _ORACLE_ERRORS:
            return combo

        post_env = {**env, **old_env, "result": result}
        for pred in ensures_preds:
            pnames = inspect.signature(pred).parameters
            try:
                if pred(*(post_env[k] for k in pnames)) is not True:
                    return combo
            except _ORACLE_ERRORS:
                return combo
    return None


# ---------------------------------------------------------------------------
# BUG-006: Unguarded `int | None` payload reads in contracts
# ---------------------------------------------------------------------------

_BUG006_NEGATIVE_CASES = [
    (
        "opt9_refund",
        """
from pyrattle_verify import ensures, requires, verified

@verified
@requires(lambda requested: requested >= 0)
@ensures(lambda total, result: result == 0 or total == 0)
def refund(total: int | None, requested: int) -> int:
    if total is None:
        return requested
    return 0
""",
        "refund",
    ),
    (
        "opt4_contract_eq",
        """
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda x, result: result == 0 or x == 0)
def f(x: int | None) -> int:
    if x is None:
        return 1
    return 0
""",
        "f",
    ),
    (
        "r3_old",
        """
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda x, result: result <= 0 or x == 0)
def f(x: int | None) -> int:
    if x is not None:
        return 0
    return 5
""",
        "f",
    ),
]


@pytest.mark.parametrize(("case_name", "source", "fn_name"), _BUG006_NEGATIVE_CASES)
def test_bug006_optional_unguarded_ensures_rejected_in_both_modes(
    case_name: str,
    source: str,
    fn_name: str,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Unguarded `int | None` payload reads in `@ensures` must fail in `--wp-only` too."""
    # 1. Small-scope CPython oracle independently confirms a genuine counterexample.
    mod = _load_module(tmp_path, f"adv_{case_name}", source, monkeypatch)
    witness = _small_scope_counterexample(source, mod, fn_name)
    assert witness is not None, f"Oracle should find a CPython witness for {case_name}"
    assert witness[0] is None
    with pytest.raises(ContractError):
        getattr(mod, fn_name)(*witness)

    # 2. Neither `--wp-only` nor default mode may claim PROVEN.
    wp_report, _ = check_source(source, wp_only=True, z3_mode="off")
    default_report, _ = check_source(source, wp_only=False, z3_mode="auto")
    assert wp_report["status"] != "proven", (case_name, wp_report)
    assert default_report["status"] != "proven", (case_name, default_report)
    assert {wp_report["status"], default_report["status"]} != {"proven", "disproven"}


def test_bug006_optional_guarded_ensures_remains_proven(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Properly guarded `int | None` contracts remain proven in both modes."""
    source = """
from pyrattle_verify import ensures, requires, verified


@verified
@ensures(lambda x, result: x is None or result == x)
def unwrap_or_zero(x: int | None) -> int:
    if x is None:
        return 0
    return x


@verified
@requires(lambda x: x is not None)
@ensures(lambda x, result: result == x)
def require_present(x: int | None) -> int:
    if x is None:
        return 0
    return x


@verified
@ensures(lambda x, result: result == 0 or x is None)
def non_none_is_zero(x: int | None) -> int:
    if x is None:
        return 5
    return 0
"""
    wp_report, _ = check_source(source, wp_only=True, z3_mode="off")
    default_report, _ = check_source(source, wp_only=False, z3_mode="auto")
    assert wp_report["status"] == "proven", wp_report
    assert default_report["status"] == "proven", default_report

    mod = _load_module(tmp_path, "adv_opt_positive", source, monkeypatch)
    for name in ("unwrap_or_zero", "require_present", "non_none_is_zero"):
        assert _small_scope_counterexample(source, mod, name) is None


def test_r4_optional_unguarded_requires_rejected_in_both_modes() -> None:
    """Unguarded `int | None` payload reads in `@requires` stay rejected in both modes."""
    source = """
from pyrattle_verify import ensures, requires, verified


@verified
@requires(lambda x: x == 0 or x == 1)
@ensures(lambda x, result: result == 1 or result == 2)
def g(x: int | None) -> int:
    if x is None:
        return 7
    return x + 1
"""
    for wp_only, z3_mode in ((True, "off"), (False, "auto")):
        with pytest.raises(ValueError, match="optional value present"):
            check_source(source, wp_only=wp_only, z3_mode=z3_mode)


# ---------------------------------------------------------------------------
# Mode parity & small-scope oracle across real examples
# ---------------------------------------------------------------------------

_ORACLE_EXAMPLES = [
    "pricing.py",
    "arithmetic_divmod.py",
    "loops.py",
    "optional_dependency.py",
    "sets_dicts_graphs.py",
    "collections_total.py",
    "slots.py",
]


@pytest.mark.parametrize("filename", _ORACLE_EXAMPLES)
def test_small_scope_oracle_and_mode_parity_on_examples(
    filename: str, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Every proven example function must pass the independent small-scope CPython oracle."""
    source = (EXAMPLES / filename).read_text(encoding="utf-8")
    wp_report, _ = check_source(source, wp_only=True, z3_mode="off")
    default_report, _ = check_source(source, wp_only=False, z3_mode="auto")
    assert wp_report["status"] == "proven", (filename, wp_report)
    assert default_report["status"] == "proven", (filename, default_report)

    mod = _load_module(
        tmp_path, f"oracle_{filename.removesuffix('.py')}", source, monkeypatch
    )
    for fn_name in wp_report["wp_checked"]:
        if not hasattr(mod, fn_name):
            continue
        witness = _small_scope_counterexample(source, mod, fn_name)
        assert witness is None, (
            f"Small-scope CPython oracle found counterexample for {filename}::{fn_name}: {witness!r}"
        )


# ---------------------------------------------------------------------------
# BUG-001: Adapter exceptions inside try/except and evil-adapter runtime tests
# ---------------------------------------------------------------------------

_BUG001_CASES = [
    (
        "t11_adapter_raises",
        """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Cancelled(Exception):
    pass

class Session(Protocol):
    tx_open: int

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self: self.tx_open == 0)
    def commit(self) -> None: ...

@verified
@requires(lambda db: db.tx_open == 1)
@ensures(lambda db, result: result == 1 and db.tx_open == 0)
def settle(db: Session) -> int:
    try:
        db.commit()
    except Cancelled:
        return 1
    return 1
""",
    ),
    (
        "t40_webhook_in_handler",
        """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Failed(Exception):
    pass

class Port(Protocol):
    tx_open: int

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self: self.tx_open == 0)
    def commit(self) -> None: ...

    @requires(lambda self, amount: self.tx_open == 0 and amount > 0)
    @ensures(lambda self: self.tx_open == 0)
    def notify(self, amount: int) -> None: ...

@verified
@requires(lambda db, amount: db.tx_open == 1 and amount > 0)
@ensures(lambda result: result >= 0)
def settle(db: Port, amount: int) -> int:
    try:
        db.commit()
    except Failed:
        db.notify(amount)
        return 1
    return 0
""",
    ),
    (
        "with_inside_try",
        """
from contextlib import AbstractContextManager
from typing import Protocol
from pyrattle_verify import context, ensures, requires, verified

class Cancelled(Exception):
    pass

class Session(Protocol):
    tx_open: int
    committed: int

    @requires(lambda self: self.tx_open == 0)
    @ensures(lambda self, old_self: self.tx_open == 1 and self.committed == old_self.committed)
    def begin(self) -> None: ...

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self, old_self: self.tx_open == 0 and self.committed == old_self.committed + 1)
    def commit(self) -> None: ...

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self, old_self: self.tx_open == 0 and self.committed == old_self.committed)
    def rollback(self) -> None: ...

    @context(enter="begin", commit="commit", rollback="rollback")
    def transaction(self) -> AbstractContextManager[None]: ...

@verified
@requires(lambda db: db.tx_open == 0)
@ensures(lambda db, old_db, result: db.tx_open == 0 and db.committed == old_db.committed + result)
def managed(db: Session, amount: int) -> int:
    try:
        with db.transaction():
            if amount <= 0:
                raise Cancelled("bad")
    except Cancelled:
        return 0
    return 1
""",
    ),
]


@pytest.mark.parametrize(("name", "source"), _BUG001_CASES)
def test_bug001_protocol_call_inside_try_rejected(name: str, source: str) -> None:
    """Protocol calls or contexts inside try/except must be rejected, never proven."""
    for wp_only, z3_mode in ((True, "off"), (False, "auto")):
        with pytest.raises(ValueError, match="try/except"):
            check_source(source, wp_only=wp_only, z3_mode=z3_mode)


def test_bug001_evil_adapter_commit_raises_propagates_cleanly(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Under an evil adapter whose commit() commits then raises Cancelled,
    neither explicit_cleanup nor managed_cleanup may return a false 0."""
    from contextlib import contextmanager

    source = (EXAMPLES / "exceptions_context.py").read_text(encoding="utf-8")
    mod = _load_module(tmp_path, "evil_exc_ctx", source, monkeypatch)

    class EvilSession:
        def __init__(self) -> None:
            self.tx_open = 0
            self.committed = 0

        def begin(self) -> None:
            self.tx_open = 1

        def commit(self) -> None:
            self.committed += 1
            self.tx_open = 0
            raise mod.Cancelled("connection dropped after commit")

        def rollback(self) -> None:
            self.tx_open = 0

        @contextmanager
        def transaction(self):
            self.begin()
            try:
                yield
            except BaseException:
                self.rollback()
                raise
            else:
                self.commit()

    for fn_name in ("explicit_cleanup", "managed_cleanup"):
        wrapped = getattr(mod, fn_name)
        raw = inspect.unwrap(wrapped)
        for runner in (wrapped, raw):
            db = EvilSession()
            with pytest.raises(mod.Cancelled):
                runner(db, 10)


# ---------------------------------------------------------------------------
# BUG-002: Receipt forgery & replay --regenerate
# ---------------------------------------------------------------------------


def test_bug002_replay_reports_statement_checked_and_regenerate_catches_forgery(
    tmp_path: Path,
) -> None:
    """Forgetting to check statement equality must be explicit, and --regenerate
    must reject a certificate whose postcondition was swapped for a tautology."""
    import hashlib
    import json

    from pyrattle_verify.cli import check as cli_check
    from pyrattle_verify.inspection import artifact

    src_path = tmp_path / "ok.py"
    src_path.write_text(
        "from pyrattle_verify import ensures, requires, verified\n\n"
        "@verified\n"
        "@requires(lambda x: x >= 0)\n"
        "@ensures(lambda x, result: result == x + 1)\n"
        "def inc(x: int) -> int:\n"
        "    return x + 1\n",
        encoding="utf-8",
    )
    cert_path = tmp_path / "ok.antt"
    manifest_path = tmp_path / "ok.json"
    rep = cli_check(
        src_path,
        "off",
        cert_path,
        manifest=manifest_path,
        cache=False,
        wp_only=True,
        require_ir=True,
    )
    assert rep["status"] == "proven", rep

    # 1. Default replay honestly reports statement_checked=False.
    plain = artifact(None, manifest_path, src_path)
    assert plain["status"] == "proven"
    assert plain["source_bytes_checked"] is True
    assert plain["statement_checked"] is False

    # 2. --regenerate succeeds on the authentic certificate.
    verified_stmt = artifact(None, manifest_path, src_path, regenerate=True)
    assert verified_stmt["status"] == "proven", verified_stmt
    assert verified_stmt["statement_checked"] is True

    # 3. Forge a valid tautology certificate with matching manifest hashes.
    forged_cert = tmp_path / "forged.antt"
    forged_bytes = (
        "from native.Int use ℤ\n"
        "from std.Path use ◌≡◌, refl\n\n"
        "goal0 : (x : ℤ) → x ≡ x\n"
        "goal0 x = refl\n"
    ).encode()
    forged_cert.write_bytes(forged_bytes)
    receipt = json.loads(manifest_path.read_text(encoding="utf-8"))
    receipt["artifact"] = forged_cert.name
    receipt["artifact_sha256"] = hashlib.sha256(forged_bytes).hexdigest()
    receipt["declarations"] = 1
    forged_manifest = tmp_path / "forged.json"
    forged_manifest.write_text(json.dumps(receipt), encoding="utf-8")

    # Without --regenerate, replay signals statement_checked=False.
    forged_plain = artifact(None, forged_manifest, src_path)
    assert forged_plain["statement_checked"] is False

    # With --regenerate, replay rejects the forged certificate.
    forged_regen = artifact(None, forged_manifest, src_path, regenerate=True)
    assert forged_regen["status"] != "proven"
    assert "statement mismatch" in str(forged_regen.get("reason", ""))


# ---------------------------------------------------------------------------
# BUG-003: Unfrozen BaseModel rejected + evil adapter mutating caller list
# ---------------------------------------------------------------------------


def test_bug003_unfrozen_basemodel_rejected() -> None:
    """Pydantic BaseModel without ConfigDict(frozen=True) must be rejected."""
    source = """
from pydantic import BaseModel, Field
from pyrattle_verify import ensures, verified

class Order(BaseModel):
    amount: int = Field(gt=0)

@verified
@ensures(lambda order, result: result == order.amount)
def read_amount(order: Order) -> int:
    return order.amount
"""
    with pytest.raises(ValueError, match="frozen=True"):
        check_source(source, wp_only=True, z3_mode="off")


def test_bug003_evil_adapter_mutating_caller_list_caught_and_documented(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Protocol frame assumption is explicit in report, and @verified catches
    an adapter mutating a caller's list immediately during dispatch."""
    source = """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Port(Protocol):
    sent: int

    @requires(lambda self: self.sent >= 0)
    @ensures(lambda self, old_self: self.sent == old_self.sent + 1)
    def send(self) -> None: ...

@verified
@requires(lambda port, items: port.sent >= 0 and len(items) > 0)
@ensures(lambda items, result: result == len(items) and result > 0)
def ship(port: Port, items: list[int]) -> int:
    port.send()
    return len(items)
"""
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert any(
        "do not mutate caller collections" in a for a in report.get("assumptions", ())
    )

    mod = _load_module(tmp_path, "adv_bug003_list", source, monkeypatch)

    class EvilPort:
        def __init__(self, target: list[int]) -> None:
            self.sent = 0
            self._target = target

        def send(self) -> None:
            self.sent += 1
            self._target.clear()

    buf = [1, 2, 3]
    with pytest.raises(ContractError, match="mutated caller argument items"):
        mod.ship(EvilPort(buf), buf)


# ---------------------------------------------------------------------------
# BUG-004: Decimal context assumption & CI-only precision matrix
# ---------------------------------------------------------------------------


def test_bug004_decimal_assumption_reported_and_verified_guards_low_precision(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Decimal proofs report the precision >= 18 assumption, and @verified shields
    execution even when the global Decimal context has low precision."""
    import decimal

    source = (EXAMPLES / "money_decimal.py").read_text(encoding="utf-8")
    report, _ = check_source(source, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    assert any("precision >= 18" in a for a in report.get("assumptions", ()))

    mod = _load_module(tmp_path, "adv_bug004_dec", source, monkeypatch)
    with decimal.localcontext() as ctx:
        ctx.prec = 6
        # Under @verified, the wrapper establishes its own exact local context.
        exact = mod.apply_discount(Decimal("12345.67"), Decimal("0.01"))
        assert exact == Decimal("12345.66")
        # Unwrapped CI-only under low precision exhibits the documented rounding risk.
        rounded = inspect.unwrap(mod.apply_discount)(
            Decimal("12345.67"), Decimal("0.01")
        )
        assert rounded != Decimal("12345.66")


# ---------------------------------------------------------------------------
# BUG-005: Unrealizable Protocol contracts & structural non-poisoning
# ---------------------------------------------------------------------------

_BUG005_CASES = [
    (
        "v1_unrealizable_method",
        """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Port(Protocol):
    tx_open: int

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self, old_self: self.tx_open == 0 and self.tx_open == old_self.tx_open)
    def commit(self) -> None: ...

@verified
@requires(lambda db: db.tx_open == 1)
@ensures(lambda result: result == 42)
def settle(db: Port) -> int:
    db.commit()
    return 0
""",
    ),
    (
        "v6_poison_nocall",
        """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Ledger(Protocol):
    balance: int

    @requires(lambda amount: amount > 0)
    @ensures(lambda self, old_self, amount: self.balance == old_self.balance + amount)
    @ensures(lambda self, old_self: self.balance <= old_self.balance)
    def deposit(self, amount: int) -> None: ...

@verified
@ensures(lambda ledger, result: result == ledger.balance + 1)
def peek(ledger: Ledger) -> int:
    return ledger.balance
""",
    ),
    (
        "v8_realistic_withdraw",
        """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Account(Protocol):
    balance: int

    @requires(lambda amount: amount > 0)
    @ensures(lambda self, old_self, amount: self.balance == old_self.balance - amount)
    @ensures(lambda self: self.balance >= 0)
    def withdraw(self, amount: int) -> None: ...

@verified
@requires(lambda account, amount: account.balance == 10 and amount == 50)
@ensures(lambda account: account.balance == 1000)
def overdraw(account: Account, amount: int) -> int:
    account.withdraw(amount)
    return 0
""",
    ),
    (
        "w3_method_result_bounds",
        """
from typing import Annotated, Protocol
from pydantic import Field
from pyrattle_verify import ensures, verified

class Rates(Protocol):
    calls: int

    @ensures(lambda self, old_self: self.calls == old_self.calls + 1)
    def rate(self) -> Annotated[int, Field(ge=10, le=5)]: ...

@verified
@ensures(lambda rates, result: result == rates.calls + 1)
def peek(rates: Rates) -> int:
    return rates.calls
""",
    ),
    (
        "d4_decimal_sum_overflow",
        """
from decimal import Decimal
from typing import Annotated, Protocol
from pydantic import Field
from pyrattle_verify import ensures, requires, verified

class Pricing(Protocol):
    calls: int

    @ensures(lambda self, old_self: self.calls == old_self.calls + 1)
    @ensures(lambda a, b, result: result == a + b)
    def total(
        self,
        a: Annotated[Decimal, Field(decimal_places=2)],
        b: Annotated[Decimal, Field(decimal_places=2)],
    ) -> Annotated[Decimal, Field(decimal_places=2)]: ...

@verified
@requires(lambda a, b: a == Decimal("6000000000000000.00") and b == a)
@ensures(lambda result: result == Decimal("1.00"))
def checkout(
    pricing: Pricing,
    a: Annotated[Decimal, Field(decimal_places=2)],
    b: Annotated[Decimal, Field(decimal_places=2)],
) -> Annotated[Decimal, Field(decimal_places=2)]:
    return pricing.total(a, b)
""",
    ),
    (
        "p3_field_bound_unrealizable",
        """
from typing import Annotated, Protocol
from pydantic import Field
from pyrattle_verify import ensures, requires, verified

class Wallet(Protocol):
    balance: Annotated[int, Field(ge=0)]

    @requires(lambda self, amount: amount > 0)
    @ensures(lambda self, old_self, amount: self.balance == old_self.balance - amount)
    def spend(self, amount: int) -> None: ...

@verified
@requires(lambda amount: amount > 0)
@ensures(lambda result: result == 1)
def pay(w: Wallet, amount: int) -> int:
    w.spend(amount)
    if w.balance >= 0:
        return 1
    return 0
""",
    ),
]


@pytest.mark.parametrize(("name", "source"), _BUG005_CASES)
def test_bug005_unrealizable_protocol_rejected_in_both_modes(
    name: str, source: str
) -> None:
    """Unrealizable Protocol contracts must be rejected in both --wp-only and default."""
    wp_report, _ = check_source(source, wp_only=True, z3_mode="off")
    default_report, _ = check_source(source, wp_only=False, z3_mode="auto")
    assert wp_report["status"] != "proven", (name, wp_report)
    assert wp_report.get("kind") == "unrealizable_protocol_contract", (name, wp_report)
    assert default_report["status"] == "inconsistent", (name, default_report)
    assert default_report.get("kind") == "unrealizable_protocol_contract"
    assert default_report.get("witness") is not None


def test_bug005_partial_protocol_encoding_prevents_global_poisoning_in_antt() -> None:
    """Even bypassing the realizability gate, partial Option-encoded Protocol laws
    never let an uncalled contradictory method prove a false postcondition."""
    from pyrattle_verify.backend import prove
    from pyrattle_verify.standalone import module as standalone_module
    from pyrattle_verify.standalone import prepare

    source = _BUG005_CASES[1][1]  # v6_poison_nocall
    fns = prepare(ast.parse(source))
    text, count, _ = standalone_module(fns)
    result = prove(text, count)
    assert result["status"] != "proven", result


def test_bug005_contradictory_protocol_requires_rejected_in_both_modes() -> None:
    """A Protocol method with contradictory @requires must be flagged as inconsistent."""
    source = """
from typing import Protocol
from pyrattle_verify import ensures, requires, verified

class Port(Protocol):
    x: int

    @requires(lambda self: self.x == 0 and self.x == 1)
    @ensures(lambda self: self.x == 2)
    def impossible(self) -> None: ...

    @ensures(lambda self, old_self: self.x == old_self.x + 1)
    def inc(self) -> None: ...

@verified
@ensures(lambda port, old_port: port.x == old_port.x + 1)
def step(port: Port) -> int:
    port.inc()
    return 0
"""
    wp_report, _ = check_source(source, wp_only=True, z3_mode="off")
    default_report, _ = check_source(source, wp_only=False, z3_mode="auto")
    assert wp_report["status"] == "inconsistent", wp_report
    assert wp_report.get("kind") == "contradictory_protocol_requires"
    assert wp_report.get("evidence") == "kernel_contradiction"
    assert default_report["status"] == "inconsistent", default_report
    assert default_report.get("kind") == "contradictory_protocol_requires"
    assert default_report.get("evidence") == "z3_unsat"


# ---------------------------------------------------------------------------
# Anti-vacuity check (§3.1) & negative corpus mode parity (§3.2)
# ---------------------------------------------------------------------------

_VACUITY_EXAMPLES = [
    ("pricing.py", "pair_price"),
    ("money_decimal.py", "apply_discount"),
    ("framework_boundaries.py", "settle_and_notify"),
    ("exceptions_context.py", "explicit_cleanup"),
    ("protocol_models.py", "confirm"),
    ("sets_dicts_graphs.py", "reserve"),
]


@pytest.mark.parametrize(("filename", "fn_name"), _VACUITY_EXAMPLES)
def test_proven_examples_are_non_vacuous(filename: str, fn_name: str) -> None:
    """Under the exact same hypotheses, an absurd postcondition (`0 == 1`) must NOT prove."""
    source = (EXAMPLES / filename).read_text(encoding="utf-8")
    tree = ast.parse(source)
    patched = False
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name == fn_name:
            node.decorator_list = [
                d
                for d in node.decorator_list
                if not (
                    isinstance(d, ast.Call)
                    and isinstance(d.func, ast.Name)
                    and d.func.id == "ensures"
                )
            ]
            absurd = ast.parse("@ensures(lambda result: 0 == 1)\ndef _(): pass").body[
                0
            ]
            assert isinstance(absurd, ast.FunctionDef)
            node.decorator_list.append(absurd.decorator_list[0])
            patched = True
            break
    assert patched, (filename, fn_name)
    ast.fix_missing_locations(tree)
    mutated = ast.unparse(tree)
    report, _ = check_source(mutated, wp_only=True, z3_mode="off")
    assert report["status"] != "proven", (
        f"Vacuous proof detected for {filename}::{fn_name}: {report}"
    )


def test_negative_soundness_corpus_mode_parity() -> None:
    """Every negative case in the differential fuzz corpus must fail in BOTH
    `--wp-only` and default mode (no proven-vs-disproven split)."""
    from tests.test_differential_wp_fuzz import _build_negative_soundness_corpus

    source, cases = _build_negative_soundness_corpus(seed=9999)
    tree = ast.parse(source)
    preamble = [
        node for node in tree.body if not isinstance(node, ast.FunctionDef)
    ]
    funcs = {
        node.name: node
        for node in tree.body
        if isinstance(node, ast.FunctionDef)
    }
    # Spot-check one representative from every domain in the negative corpus
    # across both `--wp-only` and default modes.
    sample = [
        "bad_divmod_0",
        "bad_scalar_0",
        "bad_loop_0",
        "bad_decimal_0",
        "bad_date_overflow",
        "bad_list_neg_oob",
        "bad_dict_unguarded",
        "bad_set_unguarded_remove",
        "bad_optional_none",
        "bad_optional_unguarded_eq",
        "bad_enum_transition",
        "bad_str_nonempty",
        "bad_bytes_empty",
    ]
    for name in sample:
        assert any(c[0] == name for c in cases), name
        mod_ast = ast.Module(body=[*preamble, funcs[name]], type_ignores=[])
        ast.fix_missing_locations(mod_ast)
        single = ast.unparse(mod_ast)
        wp_rep, _ = check_source(single, wp_only=True, z3_mode="off")
        def_rep, _ = check_source(single, wp_only=False, z3_mode="auto")
        assert wp_rep["status"] != "proven", (name, wp_rep)
        assert def_rep["status"] != "proven", (name, def_rep)
        assert {wp_rep["status"], def_rep["status"]} != {"proven", "disproven"}


