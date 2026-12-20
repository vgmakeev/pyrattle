"""Read local policy without loading project code or expanding include globs."""

import tomllib
from pathlib import Path


def configuration(root: Path):
    file = root / "pyproject.toml"
    if not file.is_file():
        return None
    tools = tomllib.loads(file.read_text(encoding="utf-8")).get("tool", {})
    if not isinstance(tools, dict):
        raise TypeError("Expected a [tool] table in pyproject.toml")
    table = tools.get("pyrattle")
    if table is None:
        return None
    flags = {"strict", "wp_only", "cache", "verify_on_import"}
    if not isinstance(table, dict) or set(table) - flags - {"include"}:
        raise ValueError(
            "Expected [tool.pyrattle] with include, strict, wp_only, cache and verify_on_import"
        )
    for key in flags:
        if type(table.get(key, False)) is not bool:
            raise ValueError(f"tool.pyrattle.{key} must be a boolean")
    return table


def local_policy(path: Path):
    for root in path.resolve().parents:
        if (root / "pyproject.toml").is_file():
            return root, configuration(root) or {}
    return path.resolve().parent, {}
