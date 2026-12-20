"""Resolve concrete MIR term DAGs and projections from implementation witnesses."""

from functools import cache
from typing import Any

from .nodes import Unsupported


def item(items, index):
    if type(index) is not int or not 0 <= index < len(items):
        raise Unsupported(f"unknown term or projection {index}")
    return items[index]


def witness(impls, term, trait=None):
    if term[0] != "impl_term" or term[1] not in impls:
        raise Unsupported("missing implementation witness")
    impl = impls[term[1]]
    if trait is not None and impl["trait"] != trait:
        raise Unsupported("witness trait mismatch")
    if impl.get("generics", {}).get("parameter_count", 0) != len(term[2]):
        raise Unsupported("implementation argument count mismatch")
    return impl


def part(impls, term, index, depth=64):
    if depth <= 0:
        raise Unsupported("implementation projection depth exceeded")
    impl = witness(impls, term)
    dest = item(impl["parts"], index)
    return resolve(impls, impl["generics"]["terms"], dest, term[2], depth - 1)


def resolve(impls, terms, index, parameters=(), depth=64):
    @cache
    def get(i: int) -> Any:
        if 0 <= i < len(parameters):
            return parameters[i]
        entry = item(terms, i - len(parameters))

        def prev(j):
            if not 0 <= j < i:
                raise Unsupported("cyclic or forward term dependency")
            return get(j)

        match entry:
            case ("impl_term" | "named_term" as tag, key, indices):
                return tag, key, [prev(j) for j in indices]
            case ("apply_term", source, indices):
                base = prev(source)
                if base[0] != "impl_term":
                    raise Unsupported("application needs a witness")
                return "impl_term", base[1], [*base[2], *(prev(j) for j in indices)]
            case ("part_term", source, field):
                return part(impls, prev(source), field, depth)
            case ("type_term", ("generic", j)):
                return prev(j)
            case ("array_term" | "simd_term" as tag, element, count):
                typ, n = prev(element), prev(count)
                if typ[0] != "type_term" or n[0] != "const_term":
                    raise Unsupported("invalid sequence arguments")
                return "type_term", (tag[:-5], typ[1], n[1])
            case ("const_term", n) if not 0 <= n < 2**64:
                raise Unsupported("constant term outside usize")
            case _:
                return entry

    return get(index)


def associated(impls, term, trait, index):
    for _ in range(64):
        impl = witness(impls, term, trait)
        value = item(impl["constants"], index)
        match value:
            case ("forwarded", arg, trait, index):
                term = item(term[2], arg)
            case ("const_parameter", n):
                param = item(term[2], n)
                if param[0] != "const_term":
                    raise Unsupported("expected constant parameter")
                return param
            case ("in_static", _):
                return value
            case _:
                raise Unsupported("invalid associated constant")
    raise Unsupported("forwarded constant depth exceeded")
