"""Check the wire shapes from the AnTT normal form before lowering any function."""

from typing import Any

from ._schema import ALIASES, DATA, RECORDS


class Unsupported(ValueError):
    pass


def unpack(family: str, node: Any) -> tuple[str, tuple[Any, ...]]:
    if type(node) is str:
        tag, args = node, ()
    elif type(node) is tuple and node and type(node[0]) is str and len(node) > 1:
        tag, args = node[0], node[1:]
    else:
        raise Unsupported(f"malformed {family} constructor")
    signature = DATA[family].get(tag)
    if signature is None:
        raise Unsupported(f"unknown MIR {family}.{tag}")
    if len(signature) != len(args):
        raise Unsupported(
            f"{family}.{tag} expects {len(signature)} fields, got {len(args)}"
        )
    return tag, args


def validate(family: str, node: Any) -> set[str]:
    """Check fields recursively, including branches the program may never take."""
    seen: set[str] = set()
    stack: list[tuple[str, Any]] = [(family, node)]
    while stack:
        kind, value = stack.pop()
        if kind in DATA:
            tag, args = unpack(kind, value)
            seen.add(f"{kind}.{tag}")
            signature = DATA[kind][tag]
            stack.extend((ty, v) for (_, ty), v in zip(signature, args, strict=True))
        elif kind in RECORDS:
            fields = RECORDS[kind]
            if type(value) is not dict or set(value) != {name for name, _ in fields}:
                raise Unsupported(f"invalid {kind} record fields")
            stack.extend((ty, value[name]) for name, ty in fields)
        elif kind.startswith("list[") and kind.endswith("]"):
            if type(value) is not list:
                raise Unsupported(f"expected MIR {kind}")
            stack.extend((kind[5:-1], v) for v in value)
        elif kind == "Rounding":
            if value not in (
                "toward_zero",
                "toward_negative",
                "toward_positive",
                "ties_even",
                "ties_away",
            ):
                raise Unsupported("unknown floating-point rounding mode")
        elif kind == "(int | None)":
            if value is not None and (type(value) is not int or value < 0):
                raise Unsupported("invalid optional natural")
        elif kind == "Format":
            if value not in ("binary32", "binary64"):
                raise Unsupported("unknown floating-point format")
        elif kind == "tuple[FunctionId, list[TermIndex]]":
            if not isinstance(value, tuple) or len(value) != 2:
                raise Unsupported("invalid method entry")
            stack.extend([("int", value[0]), ("list[TermIndex]", value[1])])
        elif kind == "str":
            if (
                type(value) is not str
                or not value.isascii()
                or not value.isidentifier()
            ):
                raise Unsupported("invalid system operation name")
        elif kind == "bool":
            if type(value) is not bool:
                raise Unsupported("expected MIR bool")
        elif kind in {"(IntTy | None)", "(tuple[int, int] | None)"} and value is None:
            pass
        elif ALIASES.get(kind, kind) == "int":
            if type(value) is not int or value < 0:
                raise Unsupported(f"expected a natural number for {kind}")
        else:
            raise Unsupported(f"unsupported MIR field type {kind}")
    return seen
