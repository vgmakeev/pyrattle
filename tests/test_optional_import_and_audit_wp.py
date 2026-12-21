"""Optional contracts, byte-preserving verification and mutation coverage."""

import ast
import json
import runpy
import subprocess
import sys
from pathlib import Path

import pytest

from pyrattle_verify import ContractError
from pyrattle_verify.audit import mutations
from pyrattle_verify.cli import main
from pyrattle_verify.frontend import lower
from pyrattle_verify.optional_imports import parse

EX = Path(__file__).resolve().parents[1] / "examples"
OPTIONAL = (EX / "optional_dependency.py").read_text()
HEADER = OPTIONAL.split("@verified")[0]


def cli(capsys, *argv):
    code = main([*map(str, argv), "--json"])
    return code, json.loads(capsys.readouterr().out)


@pytest.mark.parametrize(
    "error",
    ["ImportError", "ModuleNotFoundError", "(ImportError, ModuleNotFoundError)"],
)
def test_optional_guard(error, tmp_path, capsys):
    source = """try:
    from pyrattle_verify import ensures, invariant, requires, verified
    from pyrattle_verify import context, decreases, Ghost
except ImportError:
    def verified(*args, **kwargs):
        return (lambda fn: fn) if not args or not callable(args[0]) else args[0]
    def requires(*args, **kwargs):
        return lambda fn: fn
    def ensures(*args, **kwargs):
        return lambda fn: fn
    def invariant(*args, **kwargs):
        return None
    decreases = invariant
    context = requires
    class Ghost:
        pass

@verified
@requires(lambda x: x > 0)
@ensures(lambda x, result: result == x + 1)
def inc(x: int) -> int:
    return x + 1
""".replace("except ImportError:", f"except {error}:")
    file = tmp_path / "optional.py"
    file.write_text(source)
    code, report = cli(capsys, "check", file, "--wp-only")
    assert code == 0 and report["wp_checked"] == ["inc"], report
    assert report["ty"] == report["ruff"] == "passed"
    assert [f.name for f in lower(ast.parse(source))] == ["inc"]


def test_without_dependency():
    subprocess.run(
        [
            sys.executable,
            "-I",
            "-S",
            "-c",
            """
import importlib.util, runpy, sys
assert importlib.util.find_spec('pyrattle_verify') is None
f = runpy.run_path(sys.argv[1])['consume_one']
assert f(3) == 2
assert f(0) == -1
""",
            str(EX / "optional_dependency.py"),
        ],
        check=True,
    )


@pytest.mark.parametrize("mode", ["0", "1"])
def test_installed_contracts_still_active(monkeypatch, mode):
    monkeypatch.setenv("PYRATTLE_VERIFY_ON_IMPORT", mode)
    fn = runpy.run_path(str(EX / "optional_dependency.py"))["consume_one"]
    assert fn(3) == 2
    with pytest.raises(ContractError):
        fn(0)


@pytest.mark.parametrize(
    "bad",
    [
        HEADER.replace("ImportError", "Exception"),
        HEADER.replace("ImportError", "ImportError as e"),
        HEADER.replace("ImportError", "(ImportError, RuntimeError)"),
        HEADER + "else:\n    pass\n",
        HEADER + "finally:\n    pass\n",
        HEADER + "except ModuleNotFoundError:\n    pass\n",
        HEADER.replace("from pyrattle_verify", "from other"),
        HEADER.replace("import ensures", "import ensures as alias"),
        HEADER.replace("import ensures", "import arbitrary"),
        HEADER.replace("except ImportError", "    execute()\nexcept ImportError"),
        HEADER.replace("    ensures = requires", "    extra = requires"),
        HEADER.replace("    ensures = requires", "    ensures = eval"),
        HEADER.replace(
            "    ensures = requires", "    ensures = lambda p: lambda fn: exec('pass')"
        ),
        HEADER.replace("predicate: object", "predicate: eval('1')"),
        HEADER.replace("predicate: object", "predicate=__import__('os')"),
        HEADER.replace("return fn", "global y\n        return fn"),
        HEADER.replace("return fn", "nonlocal y\n        return fn"),
        HEADER.replace("return fn", "import os\n        return fn"),
        HEADER.replace("return fn", "return fn()"),
        HEADER.replace("def verified", "@wrap\n    def verified"),
        HEADER + "    print(1)\n",
        "class Before: pass\n" + HEADER,
        "def before(): pass\n" + HEADER,
        "try:\n    from pyrattle_verify import Ghost\nexcept ImportError:\n    class Ghost:\n        run()\n",
    ],
)
def test_guard_rejects_executable_or_unrelated_code(bad, tmp_path, capsys):
    file = tmp_path / "bad.py"
    file.write_text(bad + OPTIONAL[len(HEADER) :])
    code, report = cli(capsys, "check", file)
    assert code == 2 and report["status"] == "unsupported", report


def test_sibling_cache_receipt_and_audit(tmp_path, capsys):
    helper = tmp_path / "helper.py"
    helper.write_text(
        HEADER
        + """@verified
@ensures(lambda result: result >= 0)
def clamp(x: int) -> int:
    return max(0,x)
"""
    )
    client = tmp_path / "client.py"
    client.write_text(
        HEADER
        + """from .helper import clamp

@verified
@ensures(lambda result: result > 0)
def next_count(x:int)->int:
    bounded = clamp(x)
    return bounded + 1
"""
    )
    args = ("check", client, "--wp-only", "--cache")
    for hit in (False, True):
        code, report = cli(capsys, *args)
        assert code == 0 and report["cached"] is hit, report
        assert report["linked_wp"] == ["clamp"]
    manifest = tmp_path / "receipt.json"
    code, report = cli(
        capsys, *args, "--emit", tmp_path / "out.antt", "--manifest", manifest
    )
    assert code == 0 and not report["cached"], report
    replay = ("replay", "--manifest", manifest, "--source", client)
    code, report = cli(capsys, *replay)
    assert code == 0 and report["source_checked"], report
    helper.write_text(
        helper.read_text().replace("fn: T", "f: T").replace("return fn", "return f")
    )
    assert cli(capsys, *replay)[0] != 0
    code, report = cli(capsys, *args)
    assert code == 0 and not report["cached"], report
    code, report = cli(capsys, "audit", client)
    assert code in (0, 1) and not report["incomplete_reasons"], report


@pytest.mark.parametrize("weak", [False, True])
def test_nested_transaction_audit(weak, tmp_path, capsys):
    file = tmp_path / "transaction.py"
    source = (EX / "transaction_model.py").read_text()
    if weak:
        start = source.index("@ensures(\n    lambda ledger, old_ledger")
        source = source[:start] + source[source.index("def post_entry") :]
    file.write_text(source)
    code, report = cli(capsys, "audit", file, "--z3", "off")
    assert code == int(weak) and report["incomplete_reasons"] == [], report
    assert report["max_mutants_per_function"] == 32
    (fn,) = report["functions"]
    assert fn["incomplete_reasons"] == []
    drop = next(m for m in fn["mutations"] if m["kind"] == "drop-call")
    assert drop["status"] == ("survived" if weak else "wp_rejected")
    assert fn["counts"]["wp_rejected"] > 0
    assert report["status"] == ("weak_spec" if weak else "no_findings")


def test_nested_effect_blocks_and_types():
    src = """def apply(a: str, b: bytes, n: int, database: Store) -> Receipt:
    try:
        if isinstance(n, int):
            database.begin()
            database.commit()
        else:
            database.reset()
    except Failure:
        database.rollback()
    c = a + a
    d = b + b
    v = max(n, 1)
    return Receipt(a, b)
"""
    fn = parse(src).body[0]
    assert isinstance(fn, ast.FunctionDef)
    changes = list(mutations(fn, False))
    for change in changes:
        compile(change.apply(src), "<mutant>", "exec")
    kinds = [m.kind for m in changes]
    assert kinds.count("drop-call") == 4 and kinds.count("swap-calls") == 1
    assert not {
        "force-branch",
        "operator",
        "constant-return",
        "swap-arguments",
    }.intersection(kinds)


def test_incomplete_reasons(tmp_path, capsys):
    file = tmp_path / "one.py"
    file.write_text(OPTIONAL)
    code, report = cli(capsys, "audit", tmp_path, "--max-mutants", 1)
    assert code == 2 and report["incomplete_reasons"] == ["truncated"]
    file.write_text("""from datetime import date
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda d,result: result==d)
def keep(d:date)->date:
    return d
""")
    code, report = cli(capsys, "audit", file)
    assert code == 2 and report["incomplete_reasons"] == ["no_mutants"], report


@pytest.mark.parametrize(
    "module,name,kind,label",
    [
        ("unions_nested", "or_zero", "constant-return", "res: Ok"),
        ("dataclasses_stdlib", "discount_quote", "argument", "result.status"),
    ],
)
def test_projected_audit_witness(module, name, kind, label):
    from pyrattle_verify.audit import difference
    from pyrattle_verify.standalone import prepare

    source = (EX / f"{module}.py").read_text()
    tree = parse(source)
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name)
    change = next(e for e in mutations(fn, False, module=tree) if e.kind == kind)

    def view(text):
        return next(f for f in prepare(parse(text)) if f.node.name == name)

    result = difference(view(source), view(change.apply(source)), None)
    assert result["status"] == "weak_spec" and result["projection"] == label
    assert result["original"] != result["mutant"] and result["inputs"]


def test_witness_for_pure_direct_helper(tmp_path, capsys):
    file = tmp_path / "client.py"
    file.write_text("""from pyrattle_verify import ensures, verified

@verified
@ensures(lambda result,x: result==abs(x))
def magnitude(x:int)->int:
    return abs(x)

@verified
@ensures(lambda result: result>=0)
def cost(n:int)->int:
    return magnitude(n)
""")
    code, report = cli(capsys, "audit", file, "--z3", "off")
    assert code == 1 and not report["incomplete_reasons"], report
    row = report["functions"][1]
    assert row["counts"]["weak_spec"] == 2, row
    for mutation in row["mutations"]:
        assert mutation["original"] == abs(mutation["inputs"]["n"])


def test_integer_literal_returns_and_incompatible_literal_slots():
    source = """from typing import Literal
from pyrattle_verify import ensures, verified

@verified
@ensures(lambda result:result==10)
def pick(x:int) -> Literal[10,20]:
    return 10
"""
    tree = parse(source)
    fn = tree.body[-1]
    assert isinstance(fn, ast.FunctionDef)
    boundary = lower(tree)[0].info.boundary
    assert boundary is not None
    (edit,) = mutations(fn, False, boundary.slots["result"], tree)
    assert edit.kind == "variant-return" and edit.describe()["after"] == "20"
    module = ast.parse("""class Label:
    a: Literal[1,2]
    b: Literal[3,4]

def pair(n:int)->Label:
    return Label(1,3)
""")
    pair = module.body[-1]
    assert isinstance(pair, ast.FunctionDef)
    assert not list(mutations(pair, False, module=module))
