"""Evaluate upstream Grammar in AnTT and decode constructor normal forms."""

import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from typing import Any

from pyrattle_verify.native import engine

from .upstream import CHECKOUT, RATTLE

PRELUDE = """from Rattle.syntax.specs.Ast use Ast, Sort
from Rattle.syntax.specs.Grammar use file, body
from Rattle.syntax.specs.Input use from_source
from std.Option use Option
from std.List use [], ◌∷◌

"""


def decode(output: str) -> Any:
    """Decode the subset of the pinned AnTT pretty-printer used for Ast values."""
    tokens = iter(
        re.findall(r"[^\s(){};=∷]+|[(){};=∷]", re.sub(r"\{s = [^{}]*\}", "", output))
    )

    def group(ends: tuple[str, ...]) -> tuple[Any, str]:
        items: list[Any] = []
        while (word := next(tokens, "")) not in ends:
            if word in ("", ")", "}", "{", "=", ";"):
                raise ValueError(f"unexpected normal form token {word!r}")
            if word == "(":
                items.append(group((")",))[0])
            elif word == "record":
                if next(tokens) != "{":
                    raise ValueError("expected record")
                record = {}
                while True:
                    field = next(tokens)
                    if next(tokens) != "=":
                        raise ValueError("expected field")
                    record[field], end = group((";", "}"))
                    if end == "}":
                        break
                items.append(record)
            elif word.isdecimal():
                items.append(int(word))
            elif word in ("std.Bool.true", "std.Bool.false"):
                items.append(word == "std.Bool.true")
            elif word == "Rattle.syntax.specs.Ast.nil":
                items.append([])
            elif word in ("Rattle.syntax.specs.Ast.none", "std.Option.none"):
                items.append(None)
            elif word == "[]":
                items.append(b"")
            else:
                items.append(word.split(".")[-1])
        if not items:
            raise ValueError("empty normal form")
        if len(items) == 1:
            return items[0], word
        if items[1] == "∷":
            if items[-1] != b"" or any(x != "∷" for x in items[1::2]):
                raise ValueError("unexpected list")
            entries = items[:-1:2]
            if isinstance(entries[0], dict):
                if any(e["kind"] is not None for e in entries):
                    raise ValueError("expected unexpanded source")
                return b"".join(
                    bytes([e["first"]]) + e["others"] for e in entries
                ), word
            if isinstance(entries[0], bytes):
                return entries, word
            return bytes(entries), word
        match items:
            case ["some", value]:
                return value, word
            case ["cons", value, list() as rest]:
                return [value, *rest], word
            case _:
                return tuple(items), word

    try:
        return group(("",))[0]
    except StopIteration as e:
        raise ValueError("truncated normal form") from e


def _evaluate(program: str) -> str:
    mounts = RATTLE / "reference/mounts"
    lib = CHECKOUT / "antt/lib"
    project = {
        "name": "Bridge",
        "mounts": {
            "Rattle.syntax.specs": str(mounts / "syntax"),
            "Rattle.syntax.types": str(mounts / "syntax_types"),
            "std": str(lib),
            "native": str(lib / "native"),
        },
        "native-extensions": ["nat", "char", "string"],
    }
    bridge, _ = engine()
    with TemporaryDirectory(prefix="rattle-ast-") as d:
        folder = Path(d)
        (folder / "antt-project.json").write_text(json.dumps(project))
        (folder / "src").mkdir()
        (folder / "src/Lib.antt").write_text(program, encoding="utf-8")
        try:
            return str(
                bridge.normal_form(folder / "src/Lib.antt", program, "sample")
            ).strip()
        except RuntimeError as exc:
            raise ValueError(str(exc)[:500]) from exc


# Encode each byte as a character with the same ordinal, including the bytes
# of multibyte UTF-8 sequences. This avoids elaborating millions of numerals.
_BATCH = (
    PRELUDE
    + """from Prim.Native.Char use code
from Prim.Native.String use String
from Prim.Native.Nat use ℕ
from std.List use List, ◌++◌

abbrev bytes : String → List ℕ
bytes String.[] = []
bytes (String.◌∷◌ c s) = code c ∷ bytes s
"""
)


def _data(source: bytes) -> str:
    # Keep the AnTT literal lexer away from control characters.
    chunks = []
    for start in range(0, len(source), 512):
        piece = source[start : start + 512]
        if any(b < 32 and b != 10 or 127 <= b for b in piece):
            chunks.append("[ " + ", ".join(map(str, piece)) + " ]")
        else:
            chunks.append(
                "bytes " + json.dumps(piece.decode("latin1"), ensure_ascii=False)
            )
    return " ++ ".join(chunks) or "[]"


def normal_forms(sources: list[bytes], *, body: bool = False) -> list[str]:
    kind = "statement" if body else "item"
    terms = [
        f"body (from_source ({_data(s)}))" if body else f"file ({_data(s)})"
        for s in sources
    ]
    program = (
        _BATCH
        + f"\nsample : List (Option (Ast (Sort.many Sort.{kind})))\nsample = [ "
        + ", ".join(terms)
        + " ]\n"
    )
    output = _evaluate(program)
    if not output.endswith(" ∷ []"):
        raise ValueError("incomplete AnTT list")
    parts = re.split(
        r" ∷ (?=std\.Option\.(?:some|none)\b)", output.removesuffix(" ∷ []")
    )
    if len(parts) != len(sources):
        raise ValueError("wrong AnTT batch length")
    return [str(part) for part in parts]


def parse(source: bytes, *, body: bool = False) -> list[Any]:
    result = decode(normal_forms([source], body=body)[0])
    if not isinstance(result, list):
        raise TypeError("Grammar rejected input or did not normalize")
    return result
