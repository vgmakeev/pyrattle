# Working on PyRattle

| Task | Read first |
|---|---|
| Write or review Python contracts, diagnose checks, audit specifications | [PyRattle](skills/pyrattle/SKILL.md) |
| Change AnTT rules, proof generation, tactics or replay | [AnTT](skills/antt/SKILL.md) and [IR rules](docs/ir-rules.md) |

Use Python 3.14 for the development gates. Run `uv sync --locked --python 3.14`. For a fresh checkout install Rust 1.97.1 and run `./scripts/setup-antt.sh` once. Rebuild after native or pinned-source changes.

```sh
uv run --no-sync pyrattle check --wp-only --json --z3 off
uv run --no-sync ruff check .
uv run --no-sync ty check
./scripts/check-core.sh
./scripts/check-certificates.sh
uv run --no-sync python -m scripts.rattle_port.parity --check
```

Keep a positive program and a failing mutation for each proof change. Preserve fresh kernel checks, zero holes, zero added axioms and release overflow checks. Report coverage gaps and adapter assumptions. Keep the base package dependency-free. Treat `scripts/rattle_port/` as frozen research infrastructure. Keep generated outputs in ignored directories.
