"""Byte-exact receipts, projected data, row update laws and source agreement."""

import ast
import hashlib
import json
import runpy
from dataclasses import replace
from pathlib import Path

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source, verify
from pyrattle_verify.cli import main
from pyrattle_verify.frontend import lower
from pyrattle_verify.symbolic import analyze

EX = Path(__file__).resolve().parents[1] / "examples"
BINARY = (EX / "binary_receipts.py").read_text()
ROWS = (EX / "record_lists.py").read_text()
INDEXED = """from pydantic import BaseModel, ConfigDict, Field
from pyrattle_verify import requires,ensures,verified

class Row(BaseModel):
    model_config = ConfigDict(frozen=True)
    price: int = Field(ge=0)
    qty: int = Field(gt=0)

@verified
@requires(lambda items, i, p, q: -len(items) <= i < len(items) and p >= 0 and q > 0)
@ensures(lambda items,old_items: len(items)==len(old_items))
@ensures(lambda items: all(x.price>=0 and x.qty>0 for x in items))
@ensures(lambda result,old_items,i,p,q: result==sum(x.price*x.qty for x in old_items)-old_items[i].price*old_items[i].qty+p*q)
def replace(items:list[Row],i:int,p:int,q:int)->int:
    items[i]=Row(price=p,qty=q)
    return sum(x.price*x.qty for x in items)
"""
CLIENT = """from .helpers import magnitude
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda result: result >= 0)
def measure(x:int)->int:
    return magnitude(x)
"""
SIBLING = """from pyrattle_verify import ensures, verified

@verified
@ensures(lambda result: result >= 0)
def magnitude(n:int)->int:
    return abs(n)
"""


def cli(capsys, *args, code=0):
    rc = main([*map(str, args), "--json"])
    data = json.loads(capsys.readouterr().out)
    assert rc == code, data
    return data


@pytest.mark.parametrize("direct", [True, False])
def test_receipt_binds_exact_bytes(tmp_path, capsys, direct):
    folder = tmp_path / "package"
    folder.mkdir()
    source = folder / "input.py"
    source.write_bytes(CLIENT.replace("\n", "\r\n").encode())
    helper = folder / "helpers.py"
    helper.write_bytes(SIBLING.encode())
    manifest = folder / "receipt.json"
    artifact = folder / "proof.antt"
    mode = ["--wp-only"] if direct else []
    report = cli(
        capsys, "check", source, "--emit", artifact, "--manifest", manifest, *mode
    )
    assert str(tmp_path) not in manifest.read_text()
    receipt = json.loads(manifest.read_bytes())
    assert receipt["schema_version"] == 1 and receipt["pyrattle_version"]
    assert receipt["mode"] == ("wp" if direct else "whole-function")
    assert receipt["declarations"] == report["declarations"]
    assert receipt["wp_checked"] == ["measure"]
    assert receipt["translation_checked"] == report["translation_checked"]
    assert receipt["source_sha256"] == hashlib.sha256(source.read_bytes()).hexdigest()
    assert receipt["siblings"] == [
        {"name": helper.name, "sha256": hashlib.sha256(helper.read_bytes()).hexdigest()}
    ]
    assert (
        receipt["artifact_sha256"] == hashlib.sha256(artifact.read_bytes()).hexdigest()
    )
    moved = folder.rename(tmp_path / "moved")
    manifest = moved / manifest.name
    replay = ["replay", "--manifest", manifest]
    good = cli(capsys, *replay)
    assert good["source_checked"] and good["kernel_checked"] and not good["cached"]
    assert good["holes"] == good["axioms"] == 0
    for file in (source, helper, artifact):
        path = moved / file.name
        old = path.read_bytes()
        path.write_bytes(old[:-1] + b" ")
        failure = cli(capsys, *replay, code=2)
        assert "SHA-256 mismatch" in failure["reason"] and not failure["kernel_checked"]
        path.write_bytes(old)
    path = moved / source.name
    path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))
    assert not cli(capsys, *replay, "--source", path, code=2)["kernel_checked"]
    path.unlink()
    assert cli(capsys, *replay)["source_checked"] is False
    assert cli(capsys, *replay, "--source", path, code=2)["status"] == "unknown"
    manifest.write_text(
        json.dumps(receipt | {"declarations": receipt["declarations"] - 1})
    )
    assert "count mismatch" in cli(capsys, *replay, code=2)["reason"]


@pytest.mark.parametrize(
    ("source", "before", "after", "owner"),
    [
        (
            BINARY,
            'return data.startswith(b"PR',
            'return data.startswith(b"QR',
            "has_header",
        ),
        (
            BINARY,
            "packet.digest == expected",
            "packet.digest != expected",
            "checked_digest",
        ),
        (BINARY, "    port.advance(packet.digest)\n", "", "handoff"),
        (ROWS, "+ price * qty", "+ price + qty", "add_line_item"),
        (
            ROWS,
            "items.append(LineItem(price, qty))",
            "items.append(LineItem(price, 0))",
            "add_line_item",
        ),
        (
            ROWS,
            "items[-1] = LineItem(price, qty)",
            "items[-1] = LineItem(price + 1, qty)",
            "replace_last_item",
        ),
        (INDEXED, "-len(items) <= i < len(items) and ", "", "replace"),
        (INDEXED, "Row(price=p,qty=q)", "Row(price=-1,qty=q)", "replace"),
    ],
)
def test_rejected_by_kernel(source, before, after, owner):
    assert before in source
    data, _ = check_source(
        source.replace(before, after, 1), wp_only=True, z3_mode="off"
    )
    assert data.get("kind") == "wp_obligation" and data["function"] == owner, data
    assert data["status"] == "unknown" and "failed_goal" in data


@pytest.mark.parametrize("mode", ["0", "1"])
def test_runtime(mode, monkeypatch):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    ns = runpy.run_path(str(EX / "binary_receipts.py"))
    for data in [b"", b"PR", b"PR\x00", b"PR\x00\xff", b"PR\xff", bytes(range(256))]:
        assert ns["has_header"](data) is data.startswith(b"PR\x00")
    for invalid in (bytearray(b"PR\x00"), "PR"):
        with pytest.raises(TypeError):
            ns["has_header"](invalid)
        with pytest.raises(TypeError):
            ns["checked_digest"](ns["Packet"](invalid), b"a")
    digest = b"\x00\xff"
    packet = ns["Packet"](digest)
    assert ns["checked_digest"](packet, digest) == digest
    with pytest.raises(ContractError):
        ns["checked_digest"](packet, b"\xff")
    for bad in [b"", b"x" * 65]:
        with pytest.raises(TypeError):
            ns["checked_digest"](ns["Packet"](bad), bad)

    class Port:
        def __init__(self):
            self.digest = packet.digest
            self.stage = 4

        def advance(self, digest: bytes) -> None:
            assert self.digest == digest
            self.stage += 1

    port = Port()
    receipt = ns["handoff"](port, packet)
    assert receipt.stage == port.stage == 6 and receipt.digest == digest
    rs = runpy.run_path(str(EX / "record_lists.py"))
    assert rs["cart_subtotal"]([]) == 0
    rows = [rs["LineItem"](x, x + 1) for x in range(1001)]
    total = sum(x.price * x.qty for x in rows)
    assert rs["cart_subtotal"](rows) == total
    assert rs["add_line_item"](rows, 7, 3) == total + 21 and len(rows) == 1002
    assert rs["replace_last_item"](rows, 5, 2) == total + 10 and len(rows) == 1002
    with pytest.raises(ContractError):
        rs["replace_last_item"]([], 1, 2)
    with pytest.raises(TypeError):
        rs["cart_subtotal"]([rs["LineItem"](True, 1)])


def test_indexed_pydantic(tmp_path):
    path = tmp_path / "indexed.py"
    path.write_text(INDEXED)
    report, _ = check_source(INDEXED, wp_only=True, z3_mode="off")
    assert report["status"] == "proven", report
    mod = runpy.run_path(str(path))
    rows = [mod["Row"](price=i, qty=2) for i in range(4)]
    assert mod["replace"](rows, -4, 2, 5) == 22
    assert mod["replace"](rows, 2, 3, 1) == 21
    with pytest.raises(ContractError):
        mod["replace"](rows, 4, 3, 1)


def test_independent_return_detects_valid_but_different_ir():
    source = """from pyrattle_verify import ensures
@ensures(lambda result:result>=0)
def distance(x:int)->int:
    return abs(x)
"""
    (original,) = lower(ast.parse(source))
    (different,) = lower(ast.parse(source.replace("abs(x)", "abs(x+1)")))
    report = verify(analyze((different,)), wp_only=True, z3_mode="off")
    assert report["translation_checked"] == ["distance"]
    corrupt = replace(different, source_expression=original.source_expression)
    failure = verify(analyze((corrupt,)), wp_only=True, z3_mode="off")
    assert failure["status"] == "unknown" and "failed_goal" in failure
