"""Read the pinned AnTT printer's constructor notation for named MIR functions."""

import builtins
import keyword
import re
from dataclasses import dataclass, field
from typing import Any

from .nodes import Unsupported, validate
from .terms import resolve

__all__ = ["Function", "Unsupported", "bounds", "functions", "parse", "scalar"]


def parse(text: str):
    if not text.startswith("accepted "):
        raise Unsupported("reference frontend did not accept source: " + text[:300])
    tokens = iter(re.findall(r"[^\s(){};=∷]+|[(){};=∷]", text))

    def read(ends: tuple[str, ...]) -> tuple[Any, str]:
        values: list[Any] = []
        row: list[Any] = []
        while (token := next(tokens, "")) not in ends:
            if token == "(":
                row.append(read((")",))[0])
            elif token == "record":
                if next(tokens) != "{":
                    raise Unsupported("expected record")
                fields = {}
                while True:
                    key = next(tokens)
                    if key in fields or next(tokens) != "=":
                        raise Unsupported("invalid MIR field")
                    fields[key], stop = read((";", "}"))
                    if stop == "}":
                        break
                row.append(fields)
            elif token == "∷":
                if not row:
                    raise Unsupported("empty list item")
                values.append(row[0] if len(row) == 1 else tuple(row))
                row = []
            elif token == "[]":
                row.append([])
            elif token.endswith(",") and token[:-1].isdecimal():
                row.append(int(token[:-1]))
            elif token.isascii() and token.isdecimal():
                row.append(int(token))
            elif re.fullmatch(r'"[A-Za-z_][A-Za-z0-9_]*"', token):
                row.append(token[1:-1])
            elif token in ("accepted", "of_code"):
                row.append(token)
            elif token in (
                "RattleIeee.Float.binary32",
                "RattleIeee.Float.binary64",
            ) or token.startswith("RattleReference.Encoding.BuiltIn.of_"):
                row.append(token.rsplit(".", 1)[1])
            elif token.startswith("RattleIeee.Arithmetic."):
                row.append(token.removeprefix("RattleIeee.Arithmetic."))
            elif token == "std.Option.some":
                value = next(tokens)
                if not value.isdecimal():
                    raise Unsupported("unsupported optional MIR value")
                row.append(int(value))
            elif token == "std.Option.none":
                row.append(None)
            elif token in ("std.Bool.false", "std.Bool.true"):
                row.append(token == "std.Bool.true")
            elif token.startswith("RattleLanguage.Syntax."):
                row.append(token.removeprefix("RattleLanguage.Syntax."))
            else:
                raise Unsupported("unsupported MIR token " + repr(token))
        if values:
            if row != [[]]:
                raise Unsupported("missing list end")
            return values, token
        if not row:
            raise Unsupported("empty term")
        return (row[0] if len(row) == 1 else tuple(row)), token

    try:
        return read(("",))[0]
    except StopIteration as exc:
        raise Unsupported("incomplete normal form") from exc


def scalar(ty: Any) -> str:
    if ty in ("usize", "isize", "non_null", "raw_pointer"):
        return str(ty)
    if ty == "bool":
        return "bool"
    if ty == "unit":
        return "unit"
    match ty:
        case ("int", str() as word) if re.fullmatch(r"[ui](8|16|32|64|128)", word):
            return word
        case ("maybe_uninit", item):
            return "maybe:" + scalar(item)
        case ("float" | "maybe_nan" as tag, "binary32" | "binary64" as fmt):
            return ("f" if tag == "float" else "nan") + str(fmt)[-2:]
        case ("array" | "simd" as tag, item, int() as length) if length >= 0:
            if tag == "simd" and (not length or length & (length - 1)):
                raise Unsupported("invalid vector length")
            return f"{tag}:{length}:{scalar(item)}"
        case _:
            raise Unsupported(f"unsupported type {ty!r}")


def bounds(ty: str) -> tuple[int, int]:
    if not re.fullmatch(r"[ui](?:8|16|32|64|128|size)", ty):
        raise Unsupported("expected integer type, got " + ty)
    width = 64 if ty.endswith("size") else int(ty[1:])
    low = -(1 << (width - 1)) if ty[0] == "i" else 0
    return low, low + (1 << width) - 1


@dataclass(frozen=True)
class Function:
    name: str
    params: tuple[str, ...]
    result: str
    locals: tuple[Any, ...]
    body: Any
    terms: tuple[Any, ...]
    layouts: dict[str, tuple[tuple[str, ...], ...]] = field(default_factory=dict)

    impls: dict[int, Any] = field(default_factory=dict)
    statics: dict[int, Any] = field(default_factory=dict)
    thread_locals: dict[int, Any] = field(default_factory=dict)

    def term(self, index: int):
        if type(index) is not int or not 0 <= index < len(self.terms):
            raise Unsupported(f"unknown term {index}")
        return resolve(self.impls, self.terms, index)

    def kind(self, ty: Any) -> str:
        match ty:
            case ("named", int() as tid) if f"enum{tid}" in self.layouts:
                return f"enum{tid}"
            case ("generic", int() as i) if 0 <= i < len(self.terms):
                match self.term(i):
                    case ("type_term", concrete):
                        return scalar(concrete)
                    case ("named_term", int() as index, []) if (
                        f"enum{index}" in self.layouts
                    ):
                        return f"enum{index}"
                    case _:
                        pass
            case _:
                pass
        return scalar(ty)


def functions(text: str, seen: set[str] | None = None) -> dict[int, Function]:
    result: dict[int, Function] = {}
    names = set()
    match parse(text):
        case ("accepted", list() as rows) if rows:
            pass
        case _:
            raise Unsupported("expected named functions")
    layouts = {}
    impls, statics, thread_locals = {}, {}, {}
    templates = {}
    declarations = []

    for row in rows:
        match row:
            case {
                "definition": (
                    "of_impl" | "of_thread_local" as tag,
                    int() as idx,
                    dict() as data,
                )
            }:
                store, family = (
                    (impls, "Impl")
                    if tag == "of_impl"
                    else (thread_locals, "ThreadLocal")
                )
                constructors = validate(family, data)
                if seen is not None:
                    seen.update(constructors)
                if idx in store:
                    raise Unsupported("duplicate definition")
                store[idx] = data
            case {"definition": ("of_static", dict() as data)}:
                constructors = validate("Static", data)
                if seen is not None:
                    seen.update(constructors)
                if data["id"] in statics:
                    raise Unsupported("duplicate static")
                statics[data["id"]] = data
            case {"definition": ("of_code", int() as idx, dict() as data)}:
                constructors = validate("Function", data)
                if seen is not None:
                    seen.update(constructors)
                if idx in templates:
                    raise Unsupported("duplicate function ID")
                templates[idx] = row
                if not data["generics"]["parameter_count"]:
                    declarations.append(row)
            case {
                "name": [],
                "definition": ("of_type", int() as tid, dict() as definition),
            }:
                constructors = validate("TypeDefinition", definition)
                if seen is not None:
                    seen.update(constructors)
                layout = definition["repr"]
                if (
                    definition["generics"]["parameter_count"]
                    or definition["hides_niche"]
                    or layout
                    != {
                        "orders": [],
                        "discriminants": [],
                        "tag": None,
                        "align": 1,
                        "valid": None,
                    }
                    or not definition["variants"]
                    or f"enum{tid}" in layouts
                ):
                    raise Unsupported("unsupported or duplicate MIR type definition")
                layouts[f"enum{tid}"] = tuple(
                    tuple(map(scalar, fields)) for fields in definition["variants"]
                )
            case _:
                raise Unsupported("unknown definition")
    instances = {}
    next_id = max(templates, default=0) + 1

    def specialize(node, terms):
        nonlocal next_id
        if isinstance(node, list):
            return [specialize(n, terms) for n in node]
        if not isinstance(node, tuple):
            return node
        if node[0] == "function" and node[2]:
            fid = node[1]
            if fid not in templates:
                raise Unsupported("missing generic definition")
            bindings = []
            for arg in node[2]:
                if arg[0] != "known" or not 0 <= arg[1] < len(terms):
                    raise Unsupported("dynamic generic argument")
                term = resolve(impls, terms, arg[1])
                if term[0] == "type_term":
                    scalar(term[1])
                elif term[0] != "const_term":
                    raise Unsupported("non-scalar generic argument")
                bindings.append(term)
            key = (fid, tuple(bindings))
            if key not in instances:
                original = templates[fid]
                data = original["definition"][2]
                gen = data["generics"]
                if len(bindings) != gen["parameter_count"]:
                    raise Unsupported("generic arity mismatch")
                if len(instances) >= 1024:
                    raise Unsupported("specialization limit")
                ident = next_id
                next_id += 1
                instances[key] = ident
                data = {
                    **data,
                    "generics": {
                        "terms": bindings + gen["terms"],
                        "parameter_count": 0,
                    },
                }
                declarations.append(
                    {
                        "name": list(f"instance_{fid}_{ident}".encode()),
                        "definition": ("of_code", ident, data),
                    }
                )
            return ("function", instances[key], [])
        return tuple(specialize(n, terms) for n in node)

    # Calls discovered while linking enqueue concrete instances of generic bodies.
    for row in declarations:
        _, index, data = row["definition"]
        terms = tuple(data["generics"]["terms"])
        name = bytes(row["name"]).decode("ascii")
        if (
            not re.fullmatch(r"[A-Za-z][A-Za-z_0-9]*", name)
            or keyword.iskeyword(name)
            or (name in vars(builtins) and name not in {"min", "max", "sum"})
        ):
            raise Unsupported(f"unsupported function name {name!r}")
        if name in names:
            raise Unsupported("duplicate function name or ID")
        names.add(name)
        env = Function(
            name, (), "unit", (), None, terms, layouts, impls, statics, thread_locals
        )
        result[index] = Function(
            name,
            tuple(map(env.kind, data["parameters"])),
            env.kind(data["result"]),
            tuple(data["parameters"] + data["variables"]),
            specialize(data["body"], terms),
            terms,
            layouts,
            impls,
            statics,
            thread_locals,
        )
    if not result:
        raise Unsupported("no MIR functions")
    return result
