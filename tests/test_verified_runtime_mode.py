"""CI-verified production mode for @verified (PYRATTLE_VERIFY_ON_IMPORT=0)."""

import importlib.util
import sys
from pathlib import Path

import pytest

import pyrattle_verify
from pyrattle_verify import ContractError, VerificationError


def _load(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def test_verified_runtime_mode_skips_import_prover_but_keeps_full_shield(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    source = """from typing import Annotated, Protocol
from pydantic import Field
from pyrattle_verify import ensures, requires, verified


class Port(Protocol):
    tx_open: int

    @requires(lambda self: self.tx_open == 1)
    @ensures(lambda self: self.tx_open == 0)
    def commit(self) -> None: ...


@verified
@ensures(lambda x, result: result == x + 1)
def inc(x: int) -> int:
    return x + 1


@verified
@requires(lambda a, b: len(a) == 1 and len(b) == 1)
@ensures(lambda a, b, result: result == a[0] + b[0] + 1)
def sum_disjoint(a: list[int], b: list[int]) -> int:
    first = a[0]
    bumped = inc(first)
    return bumped + b[0]


@verified
@requires(lambda port, amount: port.tx_open == 1 and amount > 0)
@ensures(lambda port, amount, result: port.tx_open == 0 and result == amount)
def finish(port: Port, amount: int) -> int:
    port.commit()
    return amount


@verified
@ensures(lambda amount, result: result == amount)
def require_positive(amount: Annotated[int, Field(gt=0)]) -> Annotated[int, Field(gt=0)]:
    return amount
"""
    file = tmp_path / "prod_mod.py"
    file.write_text(source, encoding="utf-8")

    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", "0")
    monkeypatch.setitem(sys.modules, "pyrattle_antt", None)

    def _forbid_check(*_args, **_kwargs):
        raise AssertionError("check_source must not run when PYRATTLE_VERIFY_ON_IMPORT=0")

    monkeypatch.setattr("pyrattle_verify.backend.check_source", _forbid_check)
    pyrattle_verify._shield_module.cache_clear()

    mod = _load(file, "prod_mod_runtime_shield")

    # Normal calls work without AnTT/ty/Ruff at import.
    assert mod.sum_disjoint([2], [3]) == 6
    assert mod.require_positive(7) == 7

    # Exact types and disjointness are still enforced at runtime.
    with pytest.raises(TypeError):
        mod.sum_disjoint([True], [3])
    shared = [4]
    with pytest.raises(ContractError, match="distinct mutable"):
        mod.sum_disjoint(shared, shared)

    # Annotated Field bounds and Protocol adapter contracts are still enforced.
    class GoodPort:
        tx_open = 1

        def commit(self) -> None:
            self.tx_open = 0

    good = GoodPort()
    assert mod.finish(good, 10) == 10
    assert good.tx_open == 0

    with pytest.raises(ContractError, match="Annotated Field"):
        mod.require_positive(0)

    class BadPort:
        tx_open = 1

        def commit(self) -> None:
            pass

    with pytest.raises(ContractError, match="Protocol contract failed"):
        mod.finish(BadPort(), 5)

    # Dependency pinning still rejects tampered module globals.
    mod.inc = lambda x: x + 99
    with pytest.raises(VerificationError, match="replaced"):
        mod.sum_disjoint([1], [2])
