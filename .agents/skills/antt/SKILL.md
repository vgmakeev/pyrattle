---
name: antt
description: Develop or debug AnTT proof terms, WP rules and standalone replay in PyRattle through the embedded PyO3 binding. Use for kernel rejections, tactic failures and changes to the proof generator.
---

# AnTT in PyRattle

Work in a configured checkout. The [backend](../../../src/pyrattle_verify/backend.py) writes a temporary AnTT project, mounts `std` and `native` from the installed library and enables the native `nat` extension. The [loader](../../../src/pyrattle_verify/native.py) checks `PYRATTLE_ANTT_HOME`, the checkout’s `.toolchain/python` and the installed package as appropriate. Use the same binding for experiments and acceptance.

## Isolate the failing term

```sh
uv run --no-sync pytest -q tests/test_wp_native.py tests/test_ir_rules.py
uv run --no-sync python - <<'PY'
from pyrattle_verify.backend import prove

source = """from native.Int use ℤ, ring_laws, 𝟘, ◌+◌
from std.Path use ◌≡◌

goal0 : (x : ℤ) → x + 𝟘 ≡ x
goal0 x = simp ring_laws
"""
result = prove(source, 1)
assert result["status"] == "proven", result
PY
```

1. Reproduce in the smallest program that exercises the operation. Read `failed_goal` and `reason`. Inspect the generated declaration with its actual binder order. Fix parsing, imports and type mismatches before changing tactics.
2. Keep arithmetic on `native.Int` and `Prim.Native.Nat`. The standard integer and natural types are distinct. Check exact lemma names in the mounted files. Use `native.List` operations and `std.Option` for nullable integers. Require positive divisors before using the division identities imported from `native.Int`.
3. Write the tactic in expression position. Try `omega linear` for linear inequalities and decreasing ranks, `grind_qf` for quantifier-free consequences, `grind` with the needed instances for quantified facts, or `simp ring_laws` for identities. For list edits, establish bounds and length facts first. Supply the relevant lookup lemmas. A tactic failure alone gives no executable Python counterexample.
4. Change the generator at the source. Keep [Code, run, wp and sound](../../../src/pyrattle_verify/wp_checker.py) synchronized. Check [the IR rules](../../../docs/ir-rules.md) and both the positive and mutated encodings. Preserve the recursive and loop base cases.

## Replay policy

Start with `pyrattle doctor --strict --json` to test a fresh proof against the mounted libraries. Run `pyrattle replay proof.antt --json` for a single emission or standalone bundle. Compare `sha256` and `declarations` with the expected artifact. Replay checks the submitted goals and cannot recover missing trailing goals from a different build.

Use `prove(text, count)` with the expected number of declarations. Names must be contiguous from `goal0`. A successful report requires the whole project accepted, every expected declaration freshly kernel-checked, zero holes, zero added axioms, empty trust lists and exactly the native `nat` extension. Never accept a cached, assumed or omitted goal. Cached normalization is separate from proof acceptance.

Run `./scripts/check-certificates.sh` after a generator change. Set `PYRATTLE_WP_BUNDLE` to a fresh filename to retain the standalone artifact. Repeat with a different hash seed and compare bytes using [the replay commands](../../../README.md#reproduce-the-proofs). An independent process still uses the same kernel. The theorem applies to emitted programs under their stated premises.
