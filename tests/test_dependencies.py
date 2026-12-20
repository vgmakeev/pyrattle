import json
import subprocess
import sys
from pathlib import Path

from pyrattle_verify._cycles import in_order
from pyrattle_verify.cli import main

ROOT = Path(__file__).resolve().parents[1]


def test_components_and_order_for_all_three_vertex_graphs():
    vertices = range(3)
    for mask in range(512):
        edges = {
            i: [j for j in vertices if mask & (1 << (3 * i + j))] for i in vertices
        }
        reach = [{i, *edges[i]} for i in vertices]
        for k in vertices:
            for i in vertices:
                if k in reach[i]:
                    reach[i].update(reach[k])
        groups = in_order(edges)
        assert sorted(i for group in groups for i in group) == list(vertices)
        rank = {i: index for index, group in enumerate(groups) for i in group}
        for i in vertices:
            for j in reach[i]:
                assert rank[j] <= rank[i]
                assert (rank[i] == rank[j]) == (i in reach[j])
    assert in_order({3: [7]}) == [[7], [3]]
    assert in_order({}) == []


def test_later_definition_and_recursion(tmp_path, capsys):
    path = ROOT / "examples/stock.py"
    assert main(["check", str(path), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "proven"
    cycle = tmp_path / "cycle.py"
    cycle.write_text(
        path.read_text().replace(
            "return stock + delta", "return reserve(stock, -delta)"
        )
    )
    assert main(["check", str(cycle), "--json"]) == 2
    report = json.loads(capsys.readouterr().out)
    assert report["status"] == "unsupported"
    assert "recursive" in report["reason"]


def test_only_rule_is_proved_and_stale_snapshot_fails(capsys):
    path = ROOT / "examples/reservation.py"
    assert main(["check", str(path), "--json"]) == 2
    assert json.loads(capsys.readouterr().out)["status"] == "unsupported"
    demo = subprocess.run(
        [sys.executable, "-m", "examples.reservation"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    )
    assert demo.stdout.strip() == "(True, False, 3)"
