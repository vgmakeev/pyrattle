"""Evaluate Rattle's reference frontend with the in-process AnTT kernel."""

import json
import re
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

from pyrattle_verify.native import engine

from ..upstream import RATTLE

PRELUDE = """from RattleReference.Program.Crates use compile_crate
from RattleReference.Program.Linking use no_crates
from RattleReference.Names.Crates use Crate
from RattleReference.Encoding.BuiltIn use Definition, of_code
from RattleReference.Names.Items use Items, item
from RattleReference.Prelude use Outcome, List, Text, map, [], accepted, refused, text, ◌>>=◌, ◌++◌, ◌∷◌
from Prim.Native.Char use code
from Prim.Native.String use String
from Prim.Native.Nat use ℕ, ◌%◌

abbrev bytes : String → List ℕ
bytes String.[] = []
bytes (String.◌∷◌ c s) = (code c % 256) ∷ bytes s

CRATES

record Named : Type 0 where
  name : Text
  definition : Definition

abbrev named : Items → Definition → Named
named items (of_code id f) = record { name = (item items id).name; definition = of_code id f }
named _ other = record { name = []; definition = other }

SAMPLE_TYPE
sample =
  let empty = no_crates (record { max_type_depth = 64 }) (record { search_depth = 64; max_macro_depth = 64 }) in
  elim ((CHAIN) tt) [
    | accepted (crates, _) ↦ accepted (RESULT)
    | refused reason ↦ refused reason
  ]
"""


def source_literal(data: bytes) -> str:
    # Put non-ASCII and control bytes in a printable Unicode range with the
    # same low byte. This avoids elaborating millions of individual Nat terms.
    text = "".join(chr(b) if 32 <= b < 127 else chr(0x4E00 + b) for b in data)
    return (
        " ++ ".join(
            "bytes " + json.dumps(text[i : i + 512], ensure_ascii=False)
            for i in range(0, len(text), 512)
        )
        or "[]"
    )


@dataclass(frozen=True)
class Crate:
    name: str
    files: dict[str, bytes]
    dependencies: tuple[str, ...] = ()

    def definition(self, index: int) -> str:
        def names(parts):
            return (
                "[ " + ", ".join("text " + json.dumps(name) for name in parts) + " ]"
                if parts
                else "[]"
            )

        files = []
        if "" not in self.files:
            raise ValueError("each crate needs a root module")
        for path, data in sorted(self.files.items()):
            parts = path.split("::") if path else []
            if not all(re.fullmatch(r"[a-zA-Z_]\w*", part) for part in parts):
                raise ValueError("invalid module path")
            files.append(f"({names(parts)}, {source_literal(data)})")
        return (
            f"abbrev crate{index} : Crate\ncrate{index} = record {{ name = text {json.dumps(self.name)}; "
            f"dependencies = {names(self.dependencies)}; files = [ {', '.join(files)} ] }}"
        )


def query(
    crates: list[Crate],
    template: str,
    *,
    declaration: str = "sample : Outcome (List Named)",
    result: str = "map (named crates.items) crates.definitions",
) -> str:
    if not crates or crates[0].name != "core":
        raise ValueError("expected core first")
    previous = set()
    declarations = []
    chain = "compile_crate empty crate0"
    for i, crate in enumerate(crates):
        if (
            not re.fullmatch(r"[a-zA-Z_]\w*", crate.name)
            or crate.name in previous
            or not set(crate.dependencies) <= previous
        ):
            raise ValueError(f"invalid crate name or dependency order for {crate.name}")
        previous.add(crate.name)
        declarations.append(crate.definition(i))
        if i:
            chain += f" >>= λ stage{i}. compile_crate stage{i} crate{i}"
    return (
        template.replace("SAMPLE_TYPE", declaration)
        .replace("RESULT", result)
        .replace("CHAIN", chain)
        .replace("CRATES", "\n\n".join(declarations))
    )


def linked(crates: list[Crate]) -> str:
    return evaluate(query(crates, PRELUDE))


def single(source: bytes) -> list[Crate]:
    return [Crate("core", {"": b""}), Crate("sample", {"": source})]


def normal_form(source: bytes) -> str:
    return linked(single(source))


def evaluate(program: str) -> str:
    reference = RATTLE / "reference"
    config = json.loads((reference / "antt-project.json").read_text())
    mounts = {k: str((reference / v).resolve()) for k, v in config["mounts"].items()}
    mounts["RattleReference"] = str(reference)
    mounts["RattleMachineTests"] = str(RATTLE / "logic/semantics/machine/tests")
    mounts["RattleLanguageTests"] = str(RATTLE / "logic/semantics/language/tests")
    config.update(name="PyMir", mounts=mounts)
    bridge, _ = engine()
    with TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "antt-project.json").write_text(json.dumps(config))
        path = root / "src/Lib.antt"
        path.parent.mkdir()
        path.write_text(program)
        return str(bridge.normal_form(path, program, "sample"))
