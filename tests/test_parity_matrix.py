"""The parity comparison distinguishes proof replay, execution and diagnostics."""

import ast
import json

import pytest

from scripts.rattle_port.parity import EXPECTED, check_case, check_program, compare
from scripts.rattle_port.parity_cases import body_expression, cases, clauses, programs
from scripts.rattle_port.upstream import RATTLE, REV, ROOT

pytestmark = pytest.mark.skipif(
    not RATTLE.exists(), reason="requires pinned Rattle sources"
)


@pytest.fixture(scope="module")
def fixtures():
    return {c.name: c for c in cases()}


def test_snapshot_tracks_real_functions_and_distinguishes_unrun_verdicts(fixtures):
    data = json.loads((ROOT / "docs/parity.json").read_text())
    assert data["revision"] == REV
    assert data["upstream_run"] is False and data["rattle_targets_checked"] == 0
    rows = [r for r in data["rows"] if r["group"] == "scalar"]
    assert len(rows) == len(fixtures) == len(EXPECTED)
    assert sum(r["machine_matches"] for r in rows) == sum(EXPECTED.values()) == 1187
    for row in rows:
        case = fixtures[row["name"]]
        assert row["rattle"] == "not_run"
        assert (
            row["rattle_source"] == case.source
            and case.source in (RATTLE / case.path).read_text()
        )
        assert row["python_source"] == case.python()
        assert (
            row["wp_checked"]
            == row["artifact_replayed"]
            == row["translation_checked"]
            == (not case.negative)
        )
        assert row["pyrattle"] == ("disproven" if case.negative else "proven")
        assert row["machine_matches"] == row["grid"] == EXPECTED[case.name]
        assert row["negative"]["kind"] == (
            "upstream" if case.negative else "injected_exclusion"
        )
        ast.parse(case.python())


def test_import_preserves_models_ranges_and_signed_guards(fixtures):
    assert fixtures["double"].ensures[-1] == "result == count + count"
    assert fixtures["double_by_lemma"].expression == "count * 2"
    assert fixtures["signed_gap"].requires[-2:] == ("high > low", "low >= 0")
    assert fixtures["word_add"].requires[-1] == f"a + b < {2**64}"
    assert fixtures["wide_add"].ensures[0] == f"0 <= result <= {2**128 - 1}"
    assert fixtures["larger"].ensures[-2:] == (
        "not (x < y) or result == y",
        "not (x >= y) or result == x",
    )


@pytest.mark.parametrize("key", ["signed_gap", "bad_boolean"])
def test_kernel_and_cpython_negative_replays(fixtures, key, tmp_path):
    row, outputs = check_case(fixtures[key], tmp_path)
    negative = row["negative"]
    assert outputs[tuple(negative["inputs"].values())] == negative["result"]
    assert (tmp_path / f"{key}.antt").exists() == (key == "signed_gap")


@pytest.mark.parametrize(
    "observations",
    [
        [],
        [(("a", [1]), [0, 2])],
        [(("a", [2]), [0, 1])],
        [(("a", [1]), [5])],
        [(("a", [1]), [0, 1])] * 2,
    ],
)
def test_no_credit_for_missing_different_or_extra_machine_result(observations):
    with pytest.raises(ValueError):
        compare([{"name": "a"}], {"a": {(1,): 1}}, observations)


def test_no_erasure_of_unsupported_clauses_or_lossy_casts():
    with pytest.raises((TypeError, ValueError, SyntaxError)):
        clauses(b"{ result == unknown(x) }", {"result", "x"})
    x = ("named", ("plain_path", [("plain_segment", b"x", [])]))
    u8 = ("named_type", ("plain_path", [("plain_segment", b"u8", [])]))
    with pytest.raises(ValueError, match="narrowing cast"):
        body_expression([("evaluate", ("cast", x, u8), False)], {"x": "u16"}, "u8")
    plus = ("binary", x, "Plus", x)
    with pytest.raises(ValueError, match="operand"):
        body_expression(
            [("evaluate", ("binary", plus, "Minus", x), False)], {"x": "u8"}, "u8"
        )


def test_program_matrix_separates_machine_and_python_only_evidence():
    data = json.loads((ROOT / "docs/parity.json").read_text())
    rows = {r["name"]: r for r in data["rows"]}
    assert len(rows) == len(data["rows"]) == 21
    assert (
        sum(r["machine_matches"] for r in rows.values())
        == data["machine_matches"]
        == 1265
    )
    assert all(r["upstream_verdict"] == "not_run" for r in rows.values())
    assert {r["group"] for r in rows.values()} == {
        "scalar",
        "calls",
        "loop",
        "recursion",
        "mutation",
        "loop_mutation",
    }
    assert {k for k, r in rows.items() if r["machine_status"] != "compared"} == {
        "ticket",
        "grow_rows",
        "double_items",
    }
    for case in programs():
        row = rows[case.name]
        assert (
            row["rattle_source"] == case.source
            and case.source in (RATTLE / case.path).read_text()
        )
        assert (
            row["python_source"] == case.python()
            and row["machine_source"] == case.machine
        )
        assert (
            row["pyrattle"] == "proven"
            and row["artifact_replayed"]
            and row["wp_checked"]
        )
        assert row["negative"]["kind"] == "program_mutation"
        assert row["negative"]["pyrattle"] in {"unknown", "disproven"}
        assert tuple(row["negative"]["runtime_contract_error"]) in {
            probe[0] for probe in case.probes
        }
        if case.machine is None:
            assert row["machine_matches"] == 0 and "observations_sha256" not in row
            assert len(row["list_observations"]) == len(case.probes)
        else:
            assert row["machine_matches"] == len(case.probes)
            assert len(row["observations_sha256"]) == 64


@pytest.mark.parametrize(
    "name", ["after_next", "count", "down", "double_items", "grow_rows"]
)
def test_program_mutation_replay(name, tmp_path):
    case = next(c for c in programs() if c.name == name)
    row, observations = check_program(case, tmp_path)
    assert row["wp_checked"] and len(observations) == len(case.probes)
    assert row["negative"]["runtime_contract_error"] is not None
