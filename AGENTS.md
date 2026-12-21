# Working on PyRattle

| Task | Read first |
|---|---|
| Write or review Python contracts, diagnose checks, audit specifications | [PyRattle](skills/pyrattle/SKILL.md) |
| Change AnTT rules, proof generation, tactics or replay | [AnTT](skills/antt/SKILL.md) and [IR rules](docs/ir-rules.md) |

Agent discovery uses [.agents/skills/pyrattle](.agents/skills/pyrattle/SKILL.md) and [.agents/skills/antt](.agents/skills/antt/SKILL.md). Edit the canonical files under `skills/` and run `uv run --no-sync python scripts/sync_skills.py` to refresh the mirrors.

Use Python 3.14 for the development gates. Run `uv sync --locked --python 3.14`. For a fresh checkout install Rust 1.97.1 and run `./scripts/setup-antt.sh` once. Rebuild after native or pinned-source changes.

```sh
uv run --no-sync pyrattle doctor --strict --json
uv run --no-sync pyrattle check --no-cache --wp-only --json --z3 off
uv run --no-sync ruff check .
uv run --no-sync ty check
uv run --no-sync pytest -q
./scripts/check-certificates.sh
uv run --no-sync python -m scripts.rattle_port.parity --check
```

Try `uv run --no-sync pyrattle demo --out my-check` in a scratch workspace. Use `pyrattle check FILE.py --emit proof.antt --wp-only` with a new file, then `pyrattle replay proof.antt --json`. Check the expected digest, declaration count and `kernel_checked`.

Use `--cache` for local iteration only. Verify with `--no-cache` before handoff and inspect `wp_checked`, `ir_unchecked` and `cached`. Use `PYRATTLE_VERIFY_ON_IMPORT=0` for runtime-only tests after checking the same sources. Run `uv run --no-sync pyrattle audit path/to/module.py --json` to review surviving edits.

Respect the [three layers](ROADMAP.md#three-layers). Keep generic AnTT program semantics and soundness in the core. Put Python projections and exact runtime guards in type models. Put application invariants, adapter assumptions and cleanup contracts in checked clients and protocols. See [patterns](skills/pyrattle/references/patterns.md), [adapters](skills/pyrattle/references/frameworks.md) and [diagnostics](skills/pyrattle/references/errors.md).

Keep a positive program and a failing mutation for each proof change. Preserve fresh kernel checks, zero holes, zero added axioms and release overflow checks. Report coverage gaps and adapter assumptions. Keep the base package dependency-free. Treat `scripts/rattle_port/` as frozen research infrastructure. Keep generated outputs in ignored directories.
