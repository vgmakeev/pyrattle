"""Portable receipts bind a trusted emission to exact inputs, including line endings."""

import hashlib
import json
import re
from importlib.metadata import version
from pathlib import Path

from .linking import dependencies


def digest(data: bytes):
    return hashlib.sha256(data).hexdigest()


def inputs(siblings):
    files = {d.module + ".py": digest(d.source.encode()) for d in siblings}
    return [{"name": k, "sha256": v} for k, v in sorted(files.items())]


def write(target, path, source, siblings, emit, report):
    def relative(file):
        for root in (target.parent.resolve(), Path.cwd()):
            if file.resolve().is_relative_to(root):
                return file.resolve().relative_to(root).as_posix()
        return file.name

    receipt = {
        "schema_version": 1,
        "source": relative(path),
        "source_sha256": digest(source.encode()),
        "siblings": inputs(siblings),
        "artifact": relative(emit),
        "artifact_sha256": report["artifact_sha256"],
        "declarations": report["declarations"],
        "wp_checked": report["wp_checked"],
        "translation_checked": report["translation_checked"],
        "mode": report["coverage_required"],
        "pyrattle_version": version("pyrattle-verify"),
        "status": report["status"],
    }
    with target.open("x", encoding="utf-8") as out:
        json.dump(receipt, out, sort_keys=True, separators=(",", ":"))
        out.write("\n")


def valid_hash(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)


def locate(target: Path, name: str) -> Path:
    local = target.parent / name
    return local if local.exists() else Path(name)


def read(target: Path, source: Path | None):
    data = json.loads(target.read_bytes())
    if not (
        isinstance(data, dict)
        and type(data.get("schema_version")) is int
        and data["schema_version"] == 1
        and data.get("status") == "proven"
        and data.get("mode") in ("wp", "whole-function")
        and isinstance(data.get("pyrattle_version"), str)
        and type(data.get("declarations")) is int
        and data["declarations"] > 0
        and all(
            isinstance(data.get(k), list) and all(isinstance(x, str) for x in data[k])
            for k in ("wp_checked", "translation_checked")
        )
        and all(
            isinstance(data.get(k), str)
            and data[k]
            and not Path(data[k]).is_absolute()
            and ".." not in Path(data[k]).parts
            and valid_hash(data.get(k + "_sha256"))
            for k in ("source", "artifact")
        )
        and isinstance(data.get("siblings"), list)
        and all(
            isinstance(row, dict)
            and isinstance(row.get("name"), str)
            and Path(row["name"]).name == row["name"]
            and valid_hash(row.get("sha256"))
            for row in data["siblings"]
        )
    ):
        raise ValueError("Invalid proof receipt or unsupported schema")
    candidate = source or locate(target, data["source"])
    checked = source is not None or candidate.exists()
    if checked:
        raw = candidate.read_bytes()
        if digest(raw) != data["source_sha256"]:
            raise ValueError("Source SHA-256 mismatch")
        if inputs(dependencies(candidate, raw.decode())) != data["siblings"]:
            raise ValueError("Sibling name or SHA-256 mismatch")
    return data, checked
