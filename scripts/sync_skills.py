#!/usr/bin/env python3
"""Publish the canonical skills as regular files that GitHub and agents can open."""

import argparse
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def mirrors():
    for source in sorted((ROOT / "skills").rglob("*.md")):
        dest = ROOT / ".agents" / source.relative_to(ROOT)
        # The mirror is one level deeper. Links within a skill are unchanged.
        yield dest, source.read_text(encoding="utf-8").replace("](../", "](../../")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check", action="store_true", help="Check the mirror without writing"
    )
    mirror = dict(mirrors())
    if parser.parse_args().check:
        stale = set((ROOT / ".agents/skills").rglob("*.md")) - mirror.keys()
        for dest, content in mirror.items():
            if not dest.is_file() or dest.read_bytes() != content.encode():
                stale.add(dest)
        if stale:
            raise SystemExit(
                "Outdated mirrors: "
                + ", ".join(str(p.relative_to(ROOT)) for p in sorted(stale))
            )
    else:
        for dest, content in mirror.items():
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(content, encoding="utf-8")
