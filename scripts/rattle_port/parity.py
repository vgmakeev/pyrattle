"""Run the scalar and program parity matrix. Upstream verdicts require --upstream."""

import argparse
import inspect
import json
import shutil
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from pyrattle_verify import ContractError
from pyrattle_verify.backend import check_source, prove

from .mir.frontend import normal_form
from .mir.machine import simulate
from .parity_cases import Case, ProgramCase, cases, programs
from .parity_inventory import inventory
from .upstream import RATTLE, REV, ROOT

OUTPUT = ROOT / "dist/parity"
# Independently reviewed domain sizes for the fixed candidate grids.
EXPECTED = {
    "distance": 64,
    "double": 128,
    "double_by_lemma": 128,
    "increment": 9,
    "previous": 255,
    "two_less": 254,
    "gap": 10,
    "signed_gap": 10,
    "wide_add": 25,
    "word_add": 15,
    "larger": 25,
    "identity": 256,
    "bad_boolean": 8,
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def upstream_targets(rows, extra, bazel):
    """Build the original proof targets, not the extracted functions."""
    for kind, action in ((False, "build"), (True, "test")):
        labels = sorted(
            {row.target for row in rows if row.negative == kind}
            | {row.target for row in extra if row.action == action}
        )
        if labels:
            subprocess.run([bazel, action, *labels], cwd=RATTLE, check=True)


def runtime(case, source):
    namespace = {}
    # Only the closed importer and reviewed fixture models, never user files.
    exec(compile(source, case.path, "exec"), namespace)  # noqa: S102 - closed parity fixtures
    return namespace[case.name]


def result(fn, args, *, negative):
    try:
        value = fn(*args)
    except ContractError as error:
        if "failed its precondition" in str(error):
            return None
        if not negative or "failed its postcondition" not in str(error):
            raise
        return inspect.unwrap(fn)(*args)
    require(not negative, "invalid postcondition accepted by CPython")
    return value


def witness(case, source, report):
    require(
        report["status"] == "disproven"
        and report.get("function") == case.name
        and report.get("obligation", "").startswith("ensures at line "),
        f"{case.name}: expected an ensures counterexample, got {report}",
    )
    args = tuple(report["inputs"][name] for name in case.names)
    value = result(runtime(case, source), args, negative=True)
    require(
        type(value) is int and value == report.get("result"),
        f"{case.name}: witness did not replay",
    )
    return args, value


def check_case(case: Case, out: Path):
    source = case.python()
    (out / f"{case.name}.py").write_text(source)
    path = out / f"{case.name}.antt"
    report, _ = check_source(
        source, None if case.negative else path, require_ir=True, z3_mode="off"
    )
    require(
        report.get("ty") == "passed" and report.get("z3") is False,
        f"{case.name}: unexpected checker options {report}",
    )
    if not case.negative:
        require(
            report["status"] == "proven"
            and report["ir_checked"] == [case.name]
            and report["translation_checked"] == [case.name]
            and report["wp_checked"] == [case.name]
            and not report["ir_unchecked"],
            f"{case.name}: incomplete certificate {report}",
        )
        replay = prove(path.read_text(), report["declarations"])
        require(replay["status"] == "proven", f"{case.name}: replay failed {replay}")

    fn = runtime(case, source)
    outputs = {}
    for args in case.candidates():
        value = result(fn, args, negative=case.negative)
        if value is not None:
            require(type(value) is int, f"{case.name}: non-integer output")
            outputs[args] = value
    require(
        len(outputs) == EXPECTED[case.name],
        f"{case.name}: unexpected admitted grid size {len(outputs)}",
    )
    if case.negative:
        failure = report
        args, value = witness(case, source, failure)
    else:
        # Exclude a reachable output. The unmodified body must refute this
        # deliberately false guarantee on both execution engines.
        excluded = next(iter(outputs.values()))
        mutant = case.python(exclude=excluded)
        (out / f"{case.name}.mutant.py").write_text(mutant)
        failure, _ = check_source(mutant, require_ir=True, z3_mode="off")
        args, value = witness(case, mutant, failure)
        require(
            result(fn, args, negative=False) == value == excluded,
            f"{case.name}: different baseline result",
        )
    outputs[args] = value
    row = {
        "name": case.name,
        "original": case.original,
        "path": case.path,
        "target": case.target,
        "scope": (
            "false_postcondition"
            if case.negative
            else "postcondition"
            if len(case.ensures) > 1
            else "range_only"
        ),
        "expected": "open_goals" if case.negative else "proven",
        "rattle": "not_run",
        "upstream_verdict": "not_run",
        "group": "scalar",
        "machine_status": "compared",
        "pyrattle": report["status"],
        "translation_checked": case.name in report.get("translation_checked", ()),
        "wp_checked": case.name in report.get("wp_checked", ()),
        "goals": report.get("obligations"),
        "artifact_replayed": not case.negative,
        "negative": {
            "kind": "upstream" if case.negative else "injected_exclusion",
            "inputs": failure["inputs"],
            "result": value,
            "obligation": failure["obligation"],
        },
        "grid": EXPECTED[case.name],
        "exhaustive": len(case.params) == 1 or case.negative,
        "rattle_source": case.source,
        "python_source": source,
    }
    return row, outputs


def check_program(case: ProgramCase, out: Path):
    source = case.python()
    mutant = case.python(mutant=True)
    (out / f"{case.name}.py").write_text(source)
    (out / f"{case.name}.mutant.py").write_text(mutant)
    path = out / f"{case.name}.antt"
    report, functions = check_source(source, path, require_ir=True, z3_mode="off")
    names = [f.node.name for f in functions]
    require(
        report["status"] == "proven"
        and report["ty"] == "passed"
        and not report["z3"]
        and not report["ir_unchecked"]
        and case.name in names
        and set(names) == set(report["wp_checked"]) == set(report["ir_checked"]),
        f"{case.name}: incomplete WP {report}",
    )
    replay = prove(path.read_text(), report["declarations"])
    require(replay["status"] == "proven", f"{case.name}: failed replay {replay}")
    failure, _ = check_source(mutant, require_ir=True, z3_mode="off")
    require(
        failure.get("ty") == "passed"
        and not failure.get("z3", True)
        and (
            failure["status"] == "disproven"
            or (
                failure["status"] == "unknown"
                and ("failed_goal" in failure or "abstract_state" in failure)
            )
        ),
        f"{case.name}: expected proof failure {failure}",
    )
    baseline = runtime(case, source)
    changed = runtime(case, mutant)
    outputs = {}
    witness_args = None
    for args, expected, after in case.probes:
        xs = list(args)
        value = baseline(*args) if after is None else baseline(xs)
        require(
            type(value) is int
            and value == expected
            and (after is None or tuple(xs) == after),
            f"{case.name}: wrong return or final list for {args}",
        )
        outputs[args] = value
        if witness_args is None:
            try:
                if after is None:
                    changed(*args)
                else:
                    changed(list(args))
            except ContractError:
                witness_args = list(args)
    require(
        witness_args is not None and len(outputs) == len(case.probes),
        f"{case.name}: no failing runtime mutation or duplicate samples",
    )
    row = {
        "name": case.name,
        "group": case.group,
        "original": case.original,
        "path": case.path,
        "target": case.target,
        "scope": case.scope,
        "expected": "proven",
        "rattle": "not_run",
        "upstream_verdict": "not_run",
        "pyrattle": report["status"],
        "translation_checked": case.name in report["translation_checked"],
        "wp_checked": True,
        "artifact_replayed": True,
        "goals": report["obligations"],
        "negative": {
            "kind": "program_mutation",
            "change": list(case.change),
            "pyrattle": failure["status"],
            "runtime_contract_error": witness_args,
            "obligation": failure.get("obligation", "WP"),
        },
        "grid": len(outputs),
        "exhaustive": case.name in {"checked", "after_next"},
        "rattle_source": case.source,
        "python_source": source,
        "machine_source": case.machine,
        "machine_status": "compared" if case.machine is not None else "unsupported_vec",
        "machine_matches": 0,
    }
    if case.machine is None:
        row["list_observations"] = [
            {"before": list(args), "return": result, "after": list(after)}
            for args, result, after in case.probes
            if after is not None
        ]
    return row, outputs


def compare(rows, queries, observations):
    """Require every requested observation, including the negative witnesses."""
    count = 0
    pending = iter(observations)
    for row in rows:
        name = row["name"]
        results = []
        for args, expected in queries[name].items():
            actual = next(pending, None)
            encoding = [0, expected] if expected >= 0 else [1, -1 - expected]
            require(
                actual == ((name, list(args)), encoding),
                f"{name}{args}: CPython {expected}, Rattle Machine {actual}",
            )
            results.append([list(args), expected])
        row["machine_matches"] = len(results)
        row["observations_sha256"] = sha256(json.dumps(results).encode()).hexdigest()
        count += len(results)
    require(next(pending, None) is None, "unrequested machine output")
    return count


def run(out: Path, *, upstream=False):
    bazel = shutil.which("bazel") or shutil.which("bazelisk")
    if upstream and bazel is None:
        raise SystemExit(
            "Upstream verdicts require Bazel/Bazelisk and a Rattle build host"
        )
    dataset = inventory()
    selected = cases()
    require(
        len(selected) == len(EXPECTED) and set(EXPECTED) == {x.name for x in selected},
        "parity fixture set changed",
    )
    out.mkdir(parents=True, exist_ok=True)
    rows = []
    queries = {}
    with TemporaryDirectory(dir=out) as folder:
        work = Path(folder)
        for case in selected:
            row, outputs = check_case(case, work)
            rows.append(row)
            print(case.name, row["pyrattle"], len(outputs), flush=True)
            queries[case.name] = {
                tuple(
                    bool(x) if ty == "bool" else x
                    for x, (_, ty) in zip(args, case.params, strict=True)
                ): value
                for args, value in outputs.items()
            }
        extra = programs()
        require(
            len(extra) == 8 and len({c.name for c in extra} | set(EXPECTED)) == 21,
            "program fixture set changed",
        )
        machine_sources = [c.machine_source() for c in selected]
        for item in extra:
            row, outputs = check_program(item, work)
            rows.append(row)
            if item.machine is not None:
                machine_sources.append(item.machine)
                queries[item.name] = outputs
            print(
                item.name,
                row["pyrattle"],
                len(outputs),
                row["machine_status"],
                flush=True,
            )
        source = "\n\n".join(machine_sources).encode()
        (work / "fixtures.rt").write_bytes(source)
        mir = normal_form(source).encode()
        (work / "fixtures.mir.txt").write_bytes(mir)
        results = simulate(
            source,
            {"module.mir.txt": mir},
            {k: [list(args) for args in v] for k, v in queries.items()},
        )
        compared = compare(
            [row for row in rows if row["machine_status"] == "compared"],
            queries,
            results,
        )
        if upstream:
            upstream_targets(selected, extra, bazel)
            for row in rows:
                if row["group"] != "scalar":
                    row["rattle"] = "original_target_passed"
                    row["upstream_verdict"] = "adapter_not_verified"
                    continue
                row["rattle"] = (
                    "diagnostic_test_passed"
                    if row["expected"] == "open_goals"
                    else "crate_proof_passed"
                )
                row["upstream_verdict"] = row["rattle"]
        report = {
            "revision": REV,
            "profile": "programs-v2",
            "usize_bits": 64,
            "inventory": dataset["counts"],
            "machine_matches": compared,
            "rattle_targets_checked": len({r["target"] for r in rows})
            if upstream
            else 0,
            "upstream_run": upstream,
            "rows": rows,
        }
        (work / "inventory.json").write_text(
            json.dumps(dataset, indent=2, ensure_ascii=False) + "\n"
        )
        (work / "matrix.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False) + "\n"
        )
        for path in sorted(work.iterdir(), key=lambda p: p.name == "matrix.json"):
            path.replace(out / path.name)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=OUTPUT)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        action="store_true",
        help="compare local evidence with docs/parity.json",
    )
    mode.add_argument(
        "--upstream",
        action="store_true",
        help="also require the original Bazel proof and diagnostic targets",
    )
    args = parser.parse_args()
    report = run(args.out, upstream=args.upstream)
    if args.check:
        baseline = json.loads((ROOT / "docs/parity.json").read_text())
        require(
            report == baseline,
            "Parity evidence changed. Review the new matrix before updating docs/parity.json",
        )
    print(
        f"{len(report['rows'])} scenarios, {report['machine_matches']} machine matches, "
        f"{report['rattle_targets_checked']} upstream targets run"
    )
    if not args.upstream:
        print("Rattle verifier not run. Pass --upstream on a Rattle build host.")


if __name__ == "__main__":
    main()
