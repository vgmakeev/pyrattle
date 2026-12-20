"""One-arm item macros over comma-terminated identifier / string tables."""

import re

_RULE = re.compile(
    rb"\{\s*\(\s*\$\(\s*\$(\w+):ident\s*=\s*\$(\w+):literal\s*,\s*\)\*\s*\)"
    rb"\s*=>\s*\{(.*)\}\s*;?\s*\}",
    re.DOTALL,
)
_ROW = re.compile(rb'\s*([a-zA-Z_]\w*)\s*=\s*("[a-zA-Z0-9_]+")\s*,')
_REPEAT = re.compile(rb"\$\((.*?)\)\*", re.DOTALL)


def table(rule, raw):
    match = _RULE.fullmatch(rule)
    if not match or not raw.startswith(b"{") or not raw.endswith(b"}"):
        return None
    ident, literal, body = match.groups()
    if ident == literal or b'"' in body or b"//" in body or b"/*" in body:
        return None
    rows = []
    data = raw[1:-1].rstrip()
    pos = 0
    while pos < len(data):
        row = _ROW.match(data, pos)
        if not row:
            return None
        rows.append(dict(zip((ident, literal), row.groups(), strict=True)))
        pos = row.end()

    def expand(group):
        return b"".join(
            re.sub(rb"\$(\w+)", lambda m, row=row: row.get(m[1], m[0]), group[1])
            for row in rows
        )

    result = _REPEAT.sub(expand, body)
    if b"$" in result or b"$(" not in body:
        return None
    return result


def expansions(tree):
    rules = {}
    for i, entry in enumerate(tree):
        match entry[-1]:
            case ("macro_rules", name, data):
                rules[name] = data
            case (
                "macro_item",
                ("plain_path", [("plain_segment", name, [])]),
                data,
            ) if name in rules:
                expanded = table(rules[name], data)
                if expanded is not None:
                    yield i, expanded
            case _:
                pass
