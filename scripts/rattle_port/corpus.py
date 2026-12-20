"""Batch the real file and body grammar over a pinned Rattle source tree."""

import argparse
import json
import re
import subprocess
import sys
import zlib
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
from time import monotonic
from typing import Any

from .item_macros import expansions
from .syntax import decode, normal_forms
from .upstream import RATTLE, REV, ROOT, audit, git

CACHE = ROOT / "dist/rattle-ast" / REV
ERRORS = (
    ValueError,
    TypeError,
    IndexError,
    KeyError,
    RecursionError,
    subprocess.TimeoutExpired,
)


def slot(data: bytes, body: bool) -> Path:
    key = sha256(data).hexdigest()
    return CACHE / ("body" if body else "file") / key[:2] / key[2:]


def load(data: bytes, body: bool = False) -> list[Any]:
    path = slot(data, body)
    if not path.is_file():
        raise ValueError("missing AST for " + path.name[:10])
    result = decode(zlib.decompress(path.read_bytes()).decode())
    if not isinstance(result, list):
        raise TypeError("Grammar rejected " + ("function body" if body else "source"))
    return result


def chunks(inputs, limit=54000):
    batch = []
    size = 0
    for item in inputs:
        if batch and (size + len(item) > limit or len(batch) >= 175):
            yield batch
            batch = []
            size = 0
        batch.append(item)
        size += len(item)
    if batch:
        yield batch


def batch(inputs, body):
    try:
        outputs = normal_forms(inputs, body=body)
    except ERRORS as exc:
        if len(inputs) > 1:
            i = len(inputs) // 2
            yield from batch(inputs[:i], body)
            yield from batch(inputs[i:], body)
            return
        yield (inputs[0], str(exc)[:280])
        return
    for data, text in zip(inputs, outputs, strict=True):
        path = slot(data, body)
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp = path.with_suffix(".tmp")
        tmp.write_bytes(zlib.compress(text.encode(), 3))
        tmp.replace(path)
        yield (data, None)


def descendants(node):
    if isinstance(node, (tuple, list)):
        if (
            isinstance(node, tuple)
            and node[0] == "function_item"
            and isinstance(node[-1], bytes)
        ):
            yield node[-1], True
        if isinstance(node, tuple) and node[0] == "item_statement":
            yield node[-1], False
        for child in node:
            yield from descendants(child)


def inventory() -> list[Path]:
    names = (
        git("-c", "core.quotePath=false", "ls-files", "-z", "--", "rattle/*.rt")
        .rstrip("\0")
        .split("\0")
    )
    return [RATTLE.parent / p for p in names]


def pieces(path: Path):
    data = path.read_bytes()
    if len(data) < 150000:
        return [data]
    # Split the large generated syscall table only between complete functions.
    if path != RATTLE / "library/std/src/os/linux.rt":
        return [data]
    parts = re.split(rb"(?<=\n}\n\n)(?=#\[partial\]\n)", data)
    return [b"".join(chunk) for chunk in chunks(parts)]


def build(paths: list[Path], jobs: int):
    start = monotonic()
    pending = {(data, False) for path in paths for data in pieces(path)}
    seen = set()
    failures = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending:
            body = next(iter(pending))[1]
            current = sorted(data for data, kind in pending if kind == body)
            seen.update((data, body) for data in current)
            pending -= seen
            batches = list(chunks([d for d in current if not slot(d, body).exists()]))
            print(
                f"{len(current)} {'bodies' if body else 'files'}, {len(batches)} uncached batches",
                flush=True,
            )
            for i, answers in enumerate(
                pool.map(lambda b, body=body: list(batch(b, body)), batches), 1
            ):
                for data, error in answers:
                    if error:
                        failures[slot(data, body).name] = error
                if i % 12 == 0 or i == len(batches):
                    print(
                        f"{i}/{len(batches)} in {monotonic() - start:.1f}s, {len(failures)} errors",
                        flush=True,
                    )
            for data in current:
                try:
                    tree = load(data, body)
                    pending.update(descendants(tree))
                    if not body:
                        pending.update((code, False) for _, code in expansions(tree))
                except ERRORS as exc:
                    failures.setdefault(slot(data, body).name, str(exc)[:280])
            pending -= seen
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", default="")
    parser.add_argument("-j", type=int, default=5)
    args = parser.parse_args()
    audit()
    sys.setrecursionlimit(6000)
    paths = [
        p
        for p in inventory()
        if p.relative_to(RATTLE).as_posix().startswith(args.scope)
    ]
    if not paths:
        parser.error("empty scope")
    print(len(paths), "Rattle sources", flush=True)
    CACHE.mkdir(parents=True, exist_ok=True)
    errors = {}
    for prefix in (
        "compiler/proving/goals/",
        "compiler/proving/",
        "compiler/",
        "library/",
        "",
    ):
        selected = [
            p for p in paths if p.relative_to(RATTLE).as_posix().startswith(prefix)
        ]
        if selected:
            print(prefix, len(selected), flush=True)
            errors.update(build(selected, args.j))
            (CACHE / "errors.json").write_text(json.dumps(errors, indent=2))
            paths = sorted(set(paths) - set(selected))
    print(len(errors), "rejected or unreadable grammar inputs")
    if errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
