#!/bin/sh
# Run in a configured checkout. Recheck emitted proofs in a fresh process.
set -eu
if [ "$#" -gt 0 ] && [ "$*" != "--no-cache" ]; then
    echo "Certificate replay requires --no-cache" >&2
    exit 2
fi
cd "$(dirname "$0")/.."
run_checker_tool() {
    if [ "${PYRATTLE_INSTALLED:-0}" = 1 ]; then
        "$@"
    else
        uv run --no-sync "$@"
    fi
}
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for example in maximum distance balance local_total stock transfer slots state effects quantity payment pricing shipping batches collections_total loops conditional_state branch_loop nested resize conditional_calls packing cascade stack cell_loop tail stack_calls resize_loop pop_index index_loop stack_loop quantifiers recursion pydantic_models safety_shield framework_boundaries arithmetic_divmod enums_fsm temporal money_decimal protocol_models builtins_aggregates dataclasses_stdlib strings_ownership exceptions_context unions_nested sets_dicts_graphs binary_receipts record_lists optional_dependency transaction_model
do
    run_checker_tool pyrattle check --no-cache "examples/$example.py" --require-ir --json --z3 "${PYRATTLE_Z3:-off}" --emit "$out/$example.antt" >"$out/$example.json" || {
        cat "$out/$example.json" >&2
        exit 1
    }
    run_checker_tool pyrattle check --no-cache "examples/$example.py" --wp-only --json --z3 off >"$out/$example.wp" || {
        cat "$out/$example.wp" >&2
        exit 1
    }
    run_checker_tool python - "$out/$example.json" <<'PY'
import json
import sys
from pathlib import Path

from pyrattle_verify.backend import prove

report = Path(sys.argv[1])
data = json.loads(report.read_text())
if data["schema_version"] != 1 or data["status"] != "proven" or data["ir_unchecked"]:
    raise SystemExit(f"{report.stem} has incomplete coverage")
direct = json.loads(report.with_suffix(".wp").read_text())
if (data["cached"] or direct["cached"] or direct["status"] != "proven" or not direct["wp_only"] or direct["obligations"]
    or direct["ir_unchecked"] or direct["ruff"] != "passed" or direct["ty"] != "passed"
    or set(direct["wp_checked"]) != set(data["ir_checked"])):
    raise SystemExit(f"{report.stem} direct WP coverage differs")
checked = prove(report.with_suffix(".antt").read_text(), data["declarations"])
if checked["status"] != "proven":
    raise SystemExit(f"{report.stem} failed artifact replay {checked}")
print(report.stem, *data["ir_checked"])
PY
done
run_checker_tool python - "$out" <<'PY'
import ast
import json
import os
import sys
from pathlib import Path

from pyrattle_verify.standalone import bundle
from pyrattle_verify.backend import prove

modules = {}
reports = sorted(Path(sys.argv[1]).glob("*.json"))
required = set("""
Add And AnnAssign Assert Assign Attribute AugAssign BinOp BoolOp Call Compare
Constant Eq Expr Gt GtE If IfExp Is List Load Lt LtE Mult Name Not NotEq Or
Return Store Sub Subscript USub UnaryOp While Match MatchAs MatchOr MatchSingleton MatchValue match_case For Break Continue Tuple Slice ListComp comprehension GeneratorExp
Try ExceptHandler With Raise MatchClass In NotIn
""".split())
seen = set()
translated = set()
wp = set()
steps = set()
functions = obligations = 0
for report in reports:
    data = json.loads(report.read_text())
    source = Path("examples", report.stem + ".py").read_text()
    modules[report.stem] = (source, data["ir_checked"])
    tree = ast.parse(source)
    bodies = {f.name: f.body for f in tree.body if isinstance(f, ast.FunctionDef)}
    for name in data["ir_checked"]:
        for stmt in bodies[name]:
            seen.update(type(n).__name__ for n in ast.walk(stmt))
    if not set(data["translation_checked"]) <= set(data["ir_checked"]):
        raise SystemExit("translation check without a whole-function certificate")
    translated.update(f"{report.stem}.{name}" for name in data["translation_checked"])
    if not set(data["stack_step_checked"]) <= set(data["ir_checked"]):
        raise SystemExit("step check without a whole-function certificate")
    steps.update(f"{report.stem}.{name}" for name in data["stack_step_checked"])
    if mismatch := set(data["wp_checked"]) ^ set(data["ir_checked"]):
        raise SystemExit(f"{report.stem}: WP and IR coverage differ for {sorted(mismatch)}")
    wp.update(f"{report.stem}.{name}" for name in data["wp_checked"])
    functions += len(data["ir_checked"])
    obligations += data["obligations"]
if missing := required - seen:
    raise SystemExit(f"Lost certified fixture coverage for {sorted(missing)}")
print(f"{len(seen)} AST node types in certified bodies")
expected = set("""
optional_dependency.consume_one balance.withdraw balance.try_payment stock.adjust stock.reserve
pricing.pair_price pricing.confirmed_discount maximum.maximum
distance.distance local_total.add transfer.positive_part
shipping.delivery_fee batches.triple batches.available batches.spread
local_total.price slots.last_price stack.pop_latest
arithmetic_divmod.split_bill arithmetic_divmod.half_floor arithmetic_divmod.fee_bps
builtins_aggregates.clamp builtins_aggregates.abs_diff binary_receipts.checked_digest
binary_receipts.has_header dataclasses_stdlib.discount_quote enums_fsm.advance
enums_fsm.pay money_decimal.split_amount money_decimal.apply_discount
temporal.renew temporal.extend_window strings_ownership.checked_owner
pydantic_models.interval_width pydantic_models.settle
""".split())
if len(translated) < 44:
    raise SystemExit("Expected at least 44 independent source return checks")
if lost := expected - translated:
    raise SystemExit(f"Lost source-to-IR expression checks for {sorted(lost)}")
print(f"{len(translated)} source-to-IR return equalities replayed")
expected_steps = set("""
resize_loop.extend_by resize_loop.empty resize_loop.build
stack_loop.climb stack_loop.raise_top stack_loop.check_removals
""".split())
if lost := expected_steps - steps:
    raise SystemExit(f"Lost stack transition checks for {sorted(lost)}")
print(f"{len(steps)} source-to-IR stack step checks replayed")
if len(wp) != 141:
    raise SystemExit(f"Expected 141 distinct WP proofs, got {len(wp)}")
print(f"{len(wp)} WP proofs replayed, matching IR coverage for every module")
if len(reports) != 51 or functions != 141:
    raise SystemExit("Unexpected fixture coverage")
print(f"{functions} functions, {obligations} path obligations, {len(reports)} artifacts replayed")
text, count = bundle(modules)
checked = prove(text, count)
if checked["status"] != "proven":
    raise SystemExit(f"Standalone WP replay failed: {checked}")
print(f"Standalone WP replay: {functions} functions, {count} declarations, one sound theorem")
if output := os.environ.get("PYRATTLE_WP_BUNDLE"):
    with Path(output).open("x", encoding="utf-8") as dest:
        dest.write(text)
PY
