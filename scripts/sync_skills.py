#!/usr/bin/env python3
"""Publish the canonical skills as regular files that GitHub and agents can open."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def mirrors():
    for source in sorted((ROOT / "skills").rglob("*.md")):
        dest = ROOT / ".agents" / source.relative_to(ROOT)
        # The mirror is one level deeper. Links within a skill are unchanged.
        yield dest, source.read_text(encoding="utf-8").replace("](../", "](../../")


if __name__ == "__main__":
    for dest, content in mirrors():
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(content, encoding="utf-8")
