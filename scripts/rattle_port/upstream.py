"""Read pinned upstream source without patching the AnTT libraries."""

import hashlib
import os
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CHECKOUT = ROOT / "reference/rattle"
RATTLE = CHECKOUT / "rattle"
REV = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
CYCLES = RATTLE / "compiler/proving/goals/src/cycles.rt"


def git(*args: str) -> str:
    return subprocess.check_output(["git", "-C", CHECKOUT, *args], text=True).strip()


def audit() -> int:
    if git("rev-parse", "HEAD") != REV:
        raise ValueError("Unexpected upstream revision")
    names = set()
    for row in git("ls-tree", "-r", REV, "--", "rattle/logic").splitlines():
        header, name = row.split("\t", 1)
        mode, _, expected = header.split()
        path = CHECKOUT / name
        if path.is_symlink() != (mode == "120000") or not path.is_file():
            raise ValueError(f"Missing or changed upstream file {name}")
        content = (
            os.fsencode(os.readlink(path)) if path.is_symlink() else path.read_bytes()
        )
        blob = b"blob " + str(len(content)).encode() + b"\0" + content
        if hashlib.sha1(blob, usedforsecurity=False).hexdigest() != expected:
            raise ValueError(f"Changed upstream file {name}")
        if path.suffix == ".antt":
            names.add(path)
    if len(names) != 2021 or names != set((RATTLE / "logic").rglob("*.antt")):
        raise ValueError("Unexpected AnTT inventory")
    if git("status", "--porcelain", "--untracked-files=normal", "--", "rattle", "antt"):
        raise ValueError(
            "Dirty upstream checkout (including parser or symlink targets)"
        )
    return len(names)
