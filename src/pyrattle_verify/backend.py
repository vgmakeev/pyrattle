"""AnTT must check every emitted proof."""

import ast
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from ._goal_ir import Builder, Condition
from ._goal_terms import add_goal, assuming, provided
from .certificates import attach
from .effects import describe
from .frontend import Function, Goal, comparison, constant, translate
from .native import engine
from .omega_witness import extract_witness
from .optional_imports import normalize
from .shield import diagnose, lint
from .source_expression import TranslationError
from .typecheck import check_types
from .witnesses import admission, solver_module, violation


def generate(goals: list[tuple[Function, Goal]], *, assemble=None) -> str:
    lines = [
        "from native.Int use min, max, abs, linear, of_nat, ℤ, ◌-◌, ◌+◌, ◌*◌, ◌≤◌, ◌<◌",
        "from std.Path use ◌≡◌",
        "from std.Logic use ◌≢◌",
    ]
    builder = Builder()
    for i, (fn, g) in enumerate(goals):
        indices = [*range(len(fn.names)), *(len(fn.names) + j for j in g.symbols)]
        arguments = " ".join(f"x{j}" for j in indices)
        name = f"goal{i}"
        conditions = [Condition(f"h{j}", t.antt) for j, t in enumerate(g.facts)]
        claim = provided(builder.exprs, conditions, g.claim.antt)
        body = assuming(builder.exprs, conditions, "= omega linear")
        builder.walk.point = g.line
        builder.asked.advice = g.kind
        reference = add_goal(builder, name, claim, None)
        asked = builder.asked.goals[i]
        if reference != f"needs.{name}" or asked.binder != name:
            raise ValueError("Rattle goal binding mismatch")
        statement = asked.claim
        if assemble is not None:
            live = assemble(name, g)
            if live != (statement, body):
                raise ValueError("translated Rattle goal differs from packaged goal")
            statement, body = live
        lines.extend(
            [
                "",
                f"-- {fn.node.name}, line {asked.point}, {asked.advice}",
                f"{asked.binder} : ({arguments} : ℤ) → {statement}",
                f"{asked.binder} {arguments} {body}",
            ]
        )
    return "\n".join(lines) + "\n"


def accepted(
    report: dict[str, Any], count: int, *, extensions: tuple[str, ...] = ("nat",)
) -> bool:
    rows = report["declarations"]
    return bool(
        count > 0
        and report["verdict"] == "accepted"
        and report["holes"] == {"goals": 0, "declarations": 0}
        and not report["caught"]
        and not report["stopped"]
        and report["axioms"] == 0
        and not report["trust"]["assumed"]
        and not report["trust"]["on_trust"]
        and not report["trust"]["withheld"]
        and report["trust"]["extensions"] == list(extensions)
        and [r["name"] for r in rows] == [f"goal{i}" for i in range(count)]
        and all(
            r["status"] == "admitted"
            and r["kernel_checked"] is True
            and not r["assumed"]
            and not r["depends_on_holes"]
            and not r["depends_on_axioms"]
            for r in rows
        )
    )


CHECKER = "AnTT (main kernel, nat)"


def prove(source: str, count: int):
    return _check(source, count)


def replay(source: str):
    """Check exactly the goals present. Only generation knows the expected count."""
    return _check(source, None)


def _check(source: str, count: int | None):
    try:
        bridge, lib = engine()
    except (ImportError, OSError) as exc:
        return {
            "status": "unknown",
            "reason": f"Missing native AnTT. Run scripts/setup-antt.sh or install pyrattle-antt. {exc}",
        }
    with TemporaryDirectory(prefix="pyrattle-") as folder:
        root = Path(folder)
        config = {
            "name": "checks",
            "src": ".",
            "native-extensions": ["nat"],
            "mounts": {"std": str(lib), "native": str(lib / "native")},
        }
        (root / "antt-project.json").write_text(json.dumps(config))
        (root / "Lib.antt").write_text(source, encoding="utf-8")
        try:
            response = bridge.report(root / "Lib.antt", source)
        except RuntimeError as exc:
            return {"status": "unknown", "reason": str(exc)[:600]}
    stats = {}
    try:
        report = json.loads(response)
        if count is None:
            count = len(report["declarations"])
            stats = {
                "declarations": count,
                "holes": report["holes"]["goals"],
                "declarations_with_holes": report["holes"]["declarations"],
                "axioms": report["axioms"],
                "kernel_checked": False,
            }
        if accepted(report, count):
            if stats:
                stats["kernel_checked"] = True
            return {
                **stats,
                "status": "proven",
                "obligations": count,
                "checker": CHECKER,
                "binding": "pyo3",
            }
        for i, row in enumerate(report["declarations"][:count]):
            if row["name"] == f"goal{i}" and row["errors"]:
                return {
                    "status": "unknown",
                    **stats,
                    "failed_goal": i,
                    "reason": row["errors"][0].get("finding", report["verdict"]),
                }
        fallback = report["verdict"]
        if not count:
            fallback = "No certificate goals"
        elif fallback == "accepted":
            fallback = "Certificate failed the fresh PyRattle goal and trust checks"
        message = next(
            (
                e["finding"]
                for r in report["declarations"]
                for e in r["errors"]
                if "finding" in e
            ),
            fallback,
        )
    except (KeyError, TypeError, ValueError, AttributeError):
        message = "Malformed native AnTT report"
    return {**stats, "status": "unknown", "reason": message}


def verify(
    functions: list[Function],
    emit: Path | None = None,
    *,
    z3_mode: str = "auto",
    require_ir: bool = False,
    wp_only: bool = False,
    assemble=None,
):
    try:
        solver = solver_module(z3_mode)
    except (ImportError, OSError) as exc:
        return {
            "status": "unknown",
            "reason": f"Z3 unavailable ({exc}). Install pyrattle-verify[z3] or use --z3 off.",
        }
    result = _verify(functions, emit, solver, assemble, require_ir or wp_only, wp_only)
    return {**result, "z3": solver is not None}


def decision_warnings(fn: Function, solver):
    """Audit a certified conjunction without treating a converse as a requirement."""
    if not fn.info.boolean or fn.info.validations or len(fn.node.ensures) != 1:
        return
    pred = fn.node.ensures[0]
    if not pred.guarded:
        return
    where = {"function": fn.node.name, "line": pred.lineno}
    # The decision encoder admits one conjunction with a single accepting
    # leaf. Every accepting obligation is one conjunct of the specification.
    claims = [g.claim for g in fn.goals if g.result is not None and g.result.value == 1]
    if not fn.goals:
        # Direct WP has no symbolic return paths. The advertised acceptance
        # conditions can still be audited independently of the implementation.
        from .symbolic import conditions
        from .terms import Term
        from .values import inputs

        env = inputs(fn.info, {k: Term(f"x{i}") for i, k in enumerate(fn.names)})
        claims = conditions(pred.claims, env, predicate=True)
    if len(claims) != len(pred.claims):
        return
    impossible = comparison(constant(0), ast.Eq, constant(1))
    if not pred.exact:
        warning = {
            **where,
            "rule": "one-way-decision",
            "message": "This contract permits always returning False. Use result == (conditions) if all matching inputs must be accepted.",
        }
        for goal in fn.goals:
            if goal.result is None or goal.result.value != 0:
                continue
            candidate = Goal(goal.line, "converse", goal.facts + claims, impossible)
            issue = violation(fn, candidate, solver)
            if issue is not None and issue["status"] == "disproven":
                warning["rejected_match"] = issue["inputs"]
                break
        yield warning
    # An unsuccessful finite search alone is never a contradiction.
    contradiction = Goal(
        pred.lineno, "no acceptable input", fn.inputs + claims, impossible
    )
    if (
        violation(fn, contradiction, solver) is None
        and prove(generate([(fn, contradiction)]), 1)["status"] == "proven"
    ):
        yield {
            **where,
            "rule": "impossible-acceptance",
            "message": "AnTT proved the acceptance conditions contradict the input assumptions.",
        }


def _verify(functions, emit, solver, assemble, require_ir, wp_only):
    if wp_only:
        from .standalone import module

        goals = []
        skipped = {}
        combined, count, checked = module(functions)
        wp_checked = checked
        proof = combined
    else:
        goals = [(f, g) for f in functions for g in f.goals]
        proof = generate(goals, assemble=assemble)
        try:
            combined, count, checked, skipped, wp_checked = attach(
                proof, functions, len(goals)
            )
        except TranslationError as exc:
            return {"status": "unsupported", "stage": "translation", "reason": str(exc)}
    artifact_hash = None
    if emit and not (require_ir and skipped):
        from .receipts import digest

        emitted = (
            combined
            if require_ir or any(f.node.direct_wp for f in functions)
            else proof
        ).encode()
        with emit.open("xb") as output:
            output.write(emitted)
        artifact_hash = digest(emitted)
    for fn in functions:
        status = admission(fn, solver)
        evidence = "z3_unsat" if status == "unsat" else "kernel_contradiction"
        if status == "unknown" and fn.info.maps:
            return {
                "status": "unknown",
                "function": fn.node.name,
                "reason": "No concrete finite map witness found for entry conditions",
            }
        if status == "unknown":
            # Failing to find an input doesn't establish inconsistent premises.
            # Ask AnTT for a proof of a contradiction before reporting that.
            # For a uniform list predicate, exclude both the empty case
            # and a nonempty list with an arbitrary repeated element.
            contradictions = [
                (
                    fn,
                    Goal(
                        fn.node.lineno,
                        "empty domain",
                        fn.inputs + case,
                        comparison(constant(0), ast.Lt, constant(0)),
                    ),
                )
                for case in (fn.admission_cases or [[]])
            ]
            if (
                prove(generate(contradictions, assemble=assemble), len(contradictions))[
                    "status"
                ]
                != "proven"
            ):
                return {
                    "status": "unknown",
                    "function": fn.node.name,
                    "reason": "Could not establish satisfiable preconditions. Try the z3 extra or review the contract.",
                }
            status = "unsat"
        if status == "unsat":
            return {
                "status": "inconsistent",
                "kind": "contradictory_requires",
                "reason": "No input satisfies the combined preconditions and schema bounds.",
                "evidence": evidence,
                "function": fn.node.name,
                "line": fn.node.lineno,
            }
        if solver is not None:
            for goal in fn.goals:
                if (issue := violation(fn, goal, solver)) is not None:
                    return issue
    from .protocol_wp import check_realizability

    if (issue := check_realizability(functions, solver)) is not None:
        return issue
    report = prove(combined, count)
    if artifact_hash:
        report["artifact_sha256"] = artifact_hash
    if require_ir and skipped and report["status"] == "proven":
        return {
            "status": "unsupported",
            "stage": "ir",
            "reason": "Missing whole-function IR certificate",
            "ir_unchecked": list(skipped),
            "ir_unchecked_reasons": skipped,
        }
    if report["status"] == "proven":
        warnings = [
            warning
            for fn in functions
            if fn.node.name in checked
            for warning in decision_warnings(fn, solver)
        ]
        if warnings:
            report["warnings"] = warnings
        report.update(
            obligations=len(goals),
            declarations=count,
            ir_checked=checked,
            wp_checked=wp_checked,
            stack_step_checked=[
                f.node.name
                for f in functions
                if not wp_only
                and f.node.source_step is not None
                and f.node.name in checked
            ],
            translation_checked=[
                f.node.name for f in functions if f.node.source_expression is not None
            ],
            ir_unchecked=list(skipped),
            ir_unchecked_reasons=skipped,
        )
    if report.get("failed_goal", -1) >= len(goals):
        # Locations refer to the definition whose WP declaration failed.
        for owner in reversed(functions):
            if owner.wp_start is not None and owner.wp_start <= report["failed_goal"]:
                report.update(
                    kind="wp_obligation",
                    function=owner.node.name,
                    line=owner.node.lineno,
                )
                if (
                    witness := extract_witness(
                        str(report.get("reason", "")), owner.names, owner.info.boundary
                    )
                ) is not None:
                    report["antt_witness"] = witness
                break
        return {**report, "stage": "ir"}
    if solver is None and "failed_goal" in report:
        fn, goal = goals[report["failed_goal"]]
        if (issue := violation(fn, goal, None)) is not None:
            if issue["status"] == "unknown":
                issue["failed_goal"] = report["failed_goal"]
            return issue
        report.update(function=fn.node.name, line=goal.line, obligation=goal.kind)
    return report


def check_source(
    source: str,
    emit: Path | None = None,
    *,
    z3_mode: str = "auto",
    require_ir: bool = False,
    wp_only: bool = False,
    derive=None,
    assemble=None,
    siblings=(),
):
    raw = ast.parse(source)
    try:
        tree = normalize(raw)
    except (ValueError, SyntaxError):
        # Retain e.g. E722 and S110 on rejected top-level handlers.
        if safety := lint(source, raw):
            return diagnose(safety, raw), []
        raise
    issue = check_types(source, tree, siblings=siblings)
    safety = lint(source, raw)
    if issue is not None:
        if safety and safety.get("diagnostics"):
            issue.setdefault("diagnostics", []).extend(safety["diagnostics"])
        return diagnose({**issue, "stage": "ty"}, tree), []
    if safety:
        return diagnose(safety, tree), []
    external = {}
    if siblings:
        from .linking import link

        tree, external = link(tree, siblings)
    if wp_only:
        from .standalone import prepare

        functions = prepare(tree, external=external)
    else:
        functions = translate(tree, derive=derive, external=external)
    report: dict[str, Any] = {
        **verify(
            functions,
            emit,
            z3_mode=z3_mode,
            assemble=assemble,
            require_ir=require_ir,
            wp_only=wp_only,
        ),
        "ty": "passed",
        "ruff": "passed",
        "wp_only": wp_only,
    }
    if external:
        if report["status"] == "proven":
            report["linked_wp"] = sorted(external)
            for key in ("ir_checked", "wp_checked"):
                report[key] = [name for name in report[key] if name not in external]
        functions = [f for f in functions if f.node.name not in external]
    audits = {
        f.node.name: "matched" if f.node.while_audited else "skipped"
        for f in functions
        if f.node.while_audited is not None
    }
    if audits:
        report["while_translation"] = audits
    if report["status"] == "proven":
        effects = {
            fn.node.name: changes
            for fn in functions
            if fn.frames and (changes := describe(fn.info, fn.frames))
        }
        if effects:
            report["effects"] = effects
    if any(
        fn.info.records.keys() - fn.info.ports.keys()
        or fn.info.validate_call
        or fn.info.result_model
        for fn in functions
    ):
        assumptions = []
        if any(
            fn.info.validate_call
            or fn.info.validations
            or fn.info.records.keys() - fn.info.ports.keys() - fn.info.frozen_records
            or (
                fn.info.result_model is not None
                and "result" not in fn.info.frozen_records
            )
            for fn in functions
        ):
            assumptions.append(
                "Pydantic v2 enforces supported constraints on successful validation"
            )
        if any(fn.info.frozen_records for fn in functions):
            assumptions.append(
                "Frozen dataclasses use the generated initializer and checked guards"
            )
        if any(fn.info.records.keys() - fn.info.ports.keys() for fn in functions):
            assumptions.append(
                "model arguments satisfy their schemas and stay unchanged"
            )
        report["assumptions"] = assumptions
        report["validations"] = [
            {"function": fn.node.name, **event}
            for fn in functions
            for event in fn.info.validations
        ]
    ports = {
        k
        for fn in functions
        for key, k in fn.info.records.items()
        if key in fn.info.ports
    }
    if ports:
        from .protocol_wp import describe_laws

        report["protocols"] = sorted(ports)
        report["protocol_laws"] = describe_laws(functions)
        report.setdefault("assumptions", []).append(
            "Protocol methods satisfy declared contracts on normal return, do not mutate caller collections or records, and external side effects are trusted."
        )
    if any(
        (fn.info.boundary and fn.info.boundary.uses_decimal)
        or any(
            m.boundary.uses_decimal
            for model in fn.info.ports.values()
            for m in model.methods.values()
        )
        for fn in functions
    ):
        report.setdefault("assumptions", []).append(
            "Decimal operations run in an exact context with precision >= 18 (enforced under @verified; must be ensured manually in CI-only mode)"
        )
    return diagnose(report, tree), functions
