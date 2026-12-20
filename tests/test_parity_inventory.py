"""The pinned Rattle test denominator is independent of proof support."""

import json

import pytest

from scripts.rattle_port.parity_inventory import inventory
from scripts.rattle_port.upstream import RATTLE, REV

pytestmark = pytest.mark.skipif(
    not RATTLE.exists(), reason="requires pinned Rattle sources"
)


@pytest.fixture(scope="module")
def report():
    return inventory()


def test_all_test_sources_and_shell_drivers_are_accounted_for(report):
    assert json.loads(json.dumps(report)) == report
    assert report["revision"] == REV
    assert report["counts"] == {
        "files": 1256,
        "parsed": 1254,
        "rejected": 2,
        "top_level_functions": 3983,
        "with_clauses": 578,
        "with_ensures": 447,
        "shell_scripts": 86,
    }
    rows = report["files"]
    assert [row["path"] for row in rows] == sorted(
        p.relative_to(RATTLE).as_posix() for p in (RATTLE / "tests").rglob("*.rt")
    )
    assert all(row["suite"] == row["path"].split("/")[1] for row in rows)
    assert report["shell_scripts"] == sorted(
        p.relative_to(RATTLE).as_posix() for p in (RATTLE / "tests").rglob("*.sh")
    )
    assert [
        (row["path"], row["functions"]) for row in rows if row["status"] != "parsed"
    ] == [
        ("tests/errors/syntax.rt", []),
        ("tests/errors/tests/erased_control.rt", []),
    ]


def test_only_direct_declarations_count_and_clauses_keep_multiplicity(report):
    rows = {row["path"]: row["functions"] for row in report["files"]}
    # A nested module also declares by_bound in this fixture.
    assert (
        sum(fn["name"] == "by_bound" for fn in rows["tests/dialect/clones/src/main.rt"])
        == 1
    )
    assert {"name": "realigned", "clauses": ["total_if", "panics_only_if"]} in rows[
        "tests/alignment/realign/src/main.rt"
    ]
    clauses = [fn["clauses"] for functions in rows.values() for fn in functions]
    assert sum("ensures" in group for group in clauses) == 447
    assert (
        report["clause_occurrences"]["ensures"]
        == sum(group.count("ensures") for group in clauses)
        == 464
    )
