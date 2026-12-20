"""Inventory file-level function declarations in the pinned Rattle test sources.

The upstream file grammar keeps bodies opaque. Count only function items directly
declared by the file, excluding nested modules, methods, and macro expansions.
A clause occurrence is distinct from a function containing that clause.
"""

import json
import sys
from collections import Counter
from contextlib import redirect_stdout
from typing import Any

from . import corpus
from .upstream import RATTLE, REV, audit, git


def functions(tree):
    for declaration in tree:
        match declaration:
            case (
                "declared",
                _,
                _,
                _,
                ("function_item", _, name, _, _, _, _, clauses, _),
            ):
                names = []
                for clause in clauses:
                    match clause:
                        case ("contract_clause", kind, _, _, _):
                            names.append(kind.decode())
                        case _:
                            raise ValueError("Unexpected contract clause shape")
                yield {"name": name.decode(), "clauses": names}
            case ("declared", _, _, _, (tag, *_)) if tag != "function_item":
                continue
            case _:
                raise ValueError("Unexpected top-level declaration shape")


def inventory() -> dict[str, Any]:
    audit()
    paths = sorted(
        (p for p in corpus.inventory() if p.is_relative_to(RATTLE / "tests")), key=str
    )
    missing = [p for p in paths if not corpus.slot(p.read_bytes(), False).exists()]
    if missing:
        # Keep parser progress off the JSON stream. A failed build or corrupt
        # cache must never be counted as a negative Rattle grammar fixture.
        with redirect_stdout(sys.stderr):
            corpus.build(missing, jobs=4)
    files = []
    clauses = []
    occurrences = Counter()
    for path in paths:
        relative = path.relative_to(RATTLE)
        try:
            tree = corpus.load(path.read_bytes())
        except TypeError as exc:
            if str(exc) != "Grammar rejected source":
                raise
            status, items = "rejected", []
        else:
            status, items = "parsed", list(functions(tree))
        files.append(
            {
                "path": relative.as_posix(),
                "suite": relative.parts[1],
                "status": status,
                "functions": items,
            }
        )
        for item in items:
            clauses.append(item["clauses"])
            occurrences.update(item["clauses"])
    shell = sorted(
        name.removeprefix("rattle/")
        for name in git(
            "-c", "core.quotePath=false", "ls-files", "-z", "--", "rattle/tests/*.sh"
        ).split("\0")
        if name
    )
    parsed = sum(row["status"] == "parsed" for row in files)
    return {
        "revision": REV,
        "counts": {
            "files": len(files),
            "parsed": parsed,
            "rejected": len(files) - parsed,
            "top_level_functions": len(clauses),
            "with_clauses": sum(bool(c) for c in clauses),
            "with_ensures": sum("ensures" in c for c in clauses),
            "shell_scripts": len(shell),
        },
        "clause_occurrences": dict(sorted(occurrences.items())),
        "files": files,
        "shell_scripts": shell,
    }


if __name__ == "__main__":
    print(json.dumps(inventory(), indent=2, ensure_ascii=False))
