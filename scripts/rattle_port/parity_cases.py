"""Import the pinned scalar proof fixtures via Rattle's file and body grammar."""

import ast
import keyword
import re
from dataclasses import dataclass
from itertools import product
from typing import Any

from .mir.reader import bounds
from .syntax import decode, normal_forms
from .upstream import RATTLE


def ident(name: bytes) -> str:
    raw = name.decode()
    if not raw.isidentifier():
        raise ValueError(f"invalid identifier {raw!r}")
    return raw + "_" if keyword.iskeyword(raw) else raw


def binding(pattern: Any) -> str:
    match pattern:
        case ("binding", False, {"is_pinned": False}, name) | (
            "path_pattern",
            ("plain_path", [("plain_segment", name, [])]),
        ):
            return ident(name)
        case _:
            raise ValueError(f"unsupported binding {pattern!r}")


# Bazel labels name the original crate. Aliases keep the isolated MIR names
# distinct and avoid Python builtins. The original clauses stay in the source.
SUITES = (
    (
        "prover/tactics",
        "lib",
        {
            name: "increment" if name == "next" else name
            for name in (
                "distance",
                "double",
                "double_by_lemma",
                "next",
                "previous",
                "two_less",
                "gap",
                "signed_gap",
            )
        },
    ),
    ("language/wide", "main", {"add": "wide_add"}),
    ("prover/scalars/width", "main", {"add": "word_add"}),
    ("programs/separate/a", "lib", {"max": "larger"}),
    ("prover/diamond/bottom", "lib", {"same": "identity"}),
)
NEGATIVE = "tests/prover/printing.sh"


@dataclass(frozen=True)
class Case:
    path: str
    original: str
    name: str
    target: str
    source: str
    params: tuple[tuple[str, str], ...]
    result: str
    requires: tuple[str, ...]
    ensures: tuple[str, ...]
    expression: str
    negative: bool = False

    @property
    def names(self):
        return [p for p, _ in self.params]

    def python(self, exclude: int | None = None):
        args = ", ".join(self.names)
        pre = [f"@requires(lambda {args}: {clause})" for clause in self.requires]
        post = [f"@ensures(lambda {args}, result: {clause})" for clause in self.ensures]
        if exclude is not None:
            post.append(f"@ensures(lambda result: result != {exclude})")
        signature = ", ".join(f"{p}: int" for p in self.names)
        return "\n".join(
            [
                "from pyrattle_verify import ensures, requires",
                "",
                *pre,
                *post,
                f"def {self.name}({signature}) -> int:",
                f"    return {self.expression}",
                "",
            ]
        )

    def machine_source(self):
        return self.source.replace(f"fn {self.original}(", f"fn {self.name}(", 1)

    def candidates(self):
        axes = []
        for _, ty in self.params:
            lo, hi = limits(ty)
            if len(self.params) == 1 and hi - lo < 256:
                axes.append(range(lo, hi + 1))
            else:
                axes.append(
                    sorted(
                        {
                            x
                            for x in (lo, lo + 1, -1, 0, 1, 2, hi - 1, hi)
                            if lo <= x <= hi
                        }
                    )
                )
        return product(*axes)


def limits(ty):
    return (0, 1) if ty == "bool" else bounds(ty)


def scalar_type(node):
    match node:
        case ("named_type", ("plain_path", [("plain_segment", name, [])])):
            ty = name.decode()
            limits(ty)
            return ty
        case _:
            raise ValueError("expected scalar type")


def body_expression(block, params, result):
    """Keep only single-operation arms and lossless widening conversions.

    This makes the output range proof sufficient for every arithmetic site.
    Reject nested arithmetic instead of hiding an intermediate overflow.
    """

    def atom(x, expected):
        match x:
            case ("named", ("plain_path", [("plain_segment", key, [])])):
                name = ident(key)
                if params[name] == expected:
                    return name
            case ("literal", raw) if raw.isdigit():
                n = int(raw)
                lo, hi = limits(expected)
                if lo <= n <= hi:
                    return str(n)
            case (
                "cast",
                ("named", ("plain_path", [("plain_segment", key, [])])),
                target,
            ):
                name = ident(key)
                lo, hi = limits(params[name])
                a, b = limits(expected)
                if scalar_type(target) == expected and a <= lo <= hi <= b:
                    return name
            case _:
                pass
        raise ValueError(f"unsupported operand or narrowing cast {x!r}")

    def test(x):
        match x:
            case ("binary", a, "Lt", b):
                ty = params[binding(("path_pattern", a[1]))]
                return f"{atom(a, ty)} < {atom(b, ty)}"
            case ("binary", a, "AndAnd", b):
                return f"({test(a)} and {test(b)})"
            case _:
                return f"{atom(x, 'bool')} == 1"

    def value(body):
        match body:
            case [("evaluate", ("if_else", cond, yes, ("block", no)), False)]:
                return f"({value(yes)} if {test(cond)} else {value(no)})"
            case [("evaluate", ("binary", a, op, b), False)] if op in (
                "Plus",
                "Minus",
                "Star",
            ):
                symbol = {"Plus": "+", "Minus": "-", "Star": "*"}[op]
                return f"{atom(a, result)} {symbol} {atom(b, result)}"
            case [("evaluate", x, False)]:
                return atom(x, result)
            case _:
                pass
        raise ValueError(f"unsupported scalar block {body!r}")

    return value(block)


def clauses(raw, names):
    text = raw.decode().strip()
    if not (text.startswith("{") and text.endswith("}")):
        raise ValueError("expected delimited clause")
    text = text[1:-1].strip()
    if text == "result ≡ specs.larger x y":
        spec = (RATTLE / "tests/programs/separate/a/specs/Lib.antt").read_text()
        if "larger x y = cond (ltb x y) y x" not in spec:
            raise ValueError("unknown larger model")
        return ["not (x < y) or result == y", "not (x >= y) or result == x"]
    if text == "result ≡ specs.twice count":
        spec = (RATTLE / "tests/prover/tactics/specs/Lib.antt").read_text()
        if "twice count = count + count" not in spec:
            raise ValueError("unknown twice model")
        text = "result ≡ count + count"
    text = (
        text.replace("2 ^ usize_bits", str(2**64)).replace(">ℤ", ">").replace("≥ℤ", "≥")
    )
    text = re.sub(r"\bpos ([01])\b", r"\1", text)
    for a, b in [("≡", "=="), ("≥", ">="), ("≤", "<=")]:
        text = text.replace(a, b)
    result = []
    for part in text.split("×"):
        term = ast.parse(part.strip(), mode="eval").body
        if not isinstance(term, ast.Compare) or len(term.ops) != 1:
            raise ValueError("expected one comparison")
        for node in ast.walk(term):
            if isinstance(node, ast.Name) and node.id in names:
                continue
            if isinstance(node, ast.Constant) and type(node.value) is int:
                continue
            if not isinstance(
                node,
                (
                    ast.Compare,
                    ast.Lt,
                    ast.LtE,
                    ast.Gt,
                    ast.GtE,
                    ast.Eq,
                    ast.BinOp,
                    ast.Add,
                    ast.Load,
                ),
            ):
                raise TypeError(f"unmapped AnTT clause {part}")
        result.append(ast.unparse(term))
    return result


def extract():
    for suite, kind, entries in SUITES:
        path = f"tests/{suite}/src/{kind}.rt"
        source = (RATTLE / path).read_text()
        for original, alias in entries.items():
            pattern = rf"(?ms)^(?:pub )?fn {original}\(.*?^\}}$"
            (snippet,) = re.findall(pattern, source)
            yield (
                path,
                original,
                alias,
                f"//tests/{suite}:{suite.split('/')[-1]}",
                snippet,
            )
    text = (RATTLE / NEGATIVE).read_text()
    (snippet,) = re.findall(
        r"(?m)^told '(fn f\(a: bool, b: bool, c: bool\)[^']+)'", text
    )
    yield NEGATIVE, "f", "bad_boolean", "//tests/prover:printing_test", snippet


def cases() -> list[Case]:
    # Reparse the selected originals with the pinned AnTT grammar, independent
    # of the inventory cache. Never execute upstream test scripts as Python.
    selected = list(extract())
    items = []
    for output in normal_forms([row[-1].encode() for row in selected]):
        (item,) = decode(output)
        decl = item[-1]
        if decl[0] != "function_item" or decl[3] or decl[6]:
            raise ValueError("expected non-generic function")
        items.append(decl)
    bodies = normal_forms([d[-1] for d in items], body=True)
    rows = []
    for (path, original, alias, target, source), d, body in zip(
        selected, items, bodies, strict=True
    ):
        params = {
            binding(p): scalar_type(t)
            for kind, p, t in d[4]
            if kind == "pattern_parameter"
        }
        if d[2].decode() != original or len(params) != len(d[4]) or not params:
            raise ValueError("wrong function or parameter list")
        result = scalar_type(d[5])
        pre = []
        for name, ty in params.items():
            lo, hi = limits(ty)
            pre.append(f"{lo} <= {name} <= {hi}")
        lo, hi = limits(result)
        post = [f"{lo} <= result <= {hi}"]
        for kind, key, flag, qualifier, raw in d[-2]:
            if (
                kind != "contract_clause"
                or flag
                or qualifier is not None
                or key not in (b"requires", b"ensures")
            ):
                raise ValueError("unmapped contract")
            if key == b"requires":
                pre.extend(clauses(raw, set(params)))
            else:
                post.extend(clauses(raw, set(params) | {"result"}))
        rows.append(
            Case(
                path,
                original,
                alias,
                target,
                source,
                tuple(params.items()),
                result,
                tuple(pre),
                tuple(post),
                body_expression(decode(body), params, result),
                path == NEGATIVE,
            )
        )
    return rows


@dataclass(frozen=True)
class ProgramCase:
    """Reviewed adapters for pinned programs outside the scalar importer.

    The original snippet, any executable extraction and the Python model are
    separate evidence. Never evaluate the contents of a shell fixture.
    """

    name: str
    group: str
    path: str
    original: str
    target: str
    source: str
    scope: str
    body: str
    change: tuple[str, str]
    # Each probe carries input, expected return and optional final list.
    probes: tuple[tuple[tuple[int, ...], int, tuple[int, ...] | None], ...]
    machine: str | None = None
    action: str = "build"

    def python(self, *, mutant=False):
        body = self.body
        if mutant:
            before, after = self.change
            if body.count(before) != 1:
                raise ValueError(f"{self.name}: ambiguous mutation")
            body = body.replace(before, after)
        return (
            "from pyrattle_verify import decreases, ensures, invariant, requires\n\n"
            + body
            + "\n"
        )


def programs() -> list[ProgramCase]:
    def snippet(path, name):
        pattern = rf"(?ms)^( *)(?:pub )?fn {name}\(.*?^\1\}}$"
        (match,) = re.finditer(pattern, (RATTLE / path).read_text())
        return match[0]

    def line(pattern):
        (found,) = re.findall(pattern, (RATTLE / effort).read_text())
        return found

    effort = "tests/config/effort.sh"
    effort_test = "//tests/config:effort_test"
    count = line(r"count='(const fn count[^']+)'")
    down = line(r"(?m)^const fn down\(.*$")
    linked = "tests/language/linked/mid/src/lib.rt"
    app = "tests/language/linked/app/src/main.rt"
    after = snippet(linked, "after_next")
    linked_machine = "\n".join(
        (
            snippet(app, "one"),
            snippet(app, "next").replace("fn next(", "fn advance("),
            after.replace("low::next(", "advance("),
        )
    )
    imports = "tests/prover/imports/src/lib.rt"
    checked = snippet(imports, "checked")
    sizes = (RATTLE / "tests/prover/imports/specs/Sizes.antt").read_text()
    if "limit = 10" not in sizes or "IsSmall n = n < limit" not in sizes:
        raise ValueError("unexpected IsSmall definition")
    checked_machine = (
        "\n".join((snippet(imports, "next"), checked))
        .replace("next(", "small_next(")
        .replace("    prove! { IsSmall n };", "")
        .replace("    assert!(n < 10);", "")
    )
    stack = "tests/config/recursion.rt"
    descend = snippet(stack, "descend")
    linear = "tests/programs/linear/src/main.rt"
    reading = "tests/programs/allowing/reading/src/main.rt"
    facts = "tests/prover/facts/src/main.rt"
    steps = (0, 1, 2, 3, 7, 12)
    return [
        ProgramCase(
            "after_next",
            "calls",
            linked,
            "after_next",
            "//tests/language/linked/mid:mid",
            after,
            "Resolve low::next to the app definition and inline one() in Python. Check both calls on the declared u8 domain.",
            """@requires(lambda value: 0 <= value < 100)
@ensures(lambda result, value: result == value + 1)
def advance(value: int) -> int:
    return value + 1

@requires(lambda value: 0 <= value < 50)
@ensures(lambda result, value: result == value + 2)
def after_next(value: int) -> int:
    first = advance(value)
    return advance(first)""",
            ("return advance(first)", "return advance(value)"),
            tuple(((n,), n + 2, None) for n in range(50)),
            linked_machine,
        ),
        ProgramCase(
            "checked",
            "calls",
            imports,
            "checked",
            "//tests/prover/imports:imports",
            checked,
            "Check the successful assertion domain n < 10. Remove prove! and assert! macros only from the isolated machine input.",
            """@requires(lambda n: 0 <= n < 10)
@ensures(lambda result, n: result == n + 1)
def small_next(n: int) -> int:
    return n + 1

@requires(lambda n: 0 <= n < 10)
@ensures(lambda result, n: result == n + 1)
def checked(n: int) -> int:
    assert n < 10
    return small_next(n)""",
            ("return small_next(n)", "return small_next(n + 1)"),
            tuple(((n,), n + 1, None) for n in range(10)),
            checked_machine,
        ),
        ProgramCase(
            "count",
            "loop",
            effort,
            "count",
            effort_test,
            count,
            "Original u64 loop and return. Python additionally proves progress with to - n.",
            """@requires(lambda to: 0 <= to < 18446744073709551616)
@ensures(lambda result: result == 7)
def count(to: int) -> int:
    n = 0
    while n < to:
        invariant(0 <= n and 0 <= to - n)
        decreases(to - n)
        n += 1
    return 7""",
            ("0 <= to - n", "0 < n and 0 <= to - n"),
            tuple(((n,), 7, None) for n in steps),
            count,
            "test",
        ),
        ProgramCase(
            "down",
            "recursion",
            effort,
            "down",
            effort_test,
            down,
            "Original u64 recursion. Python proves descent and the base result for all valid inputs.",
            """@requires(lambda left: 0 <= left < 18446744073709551616)
@ensures(lambda result: result == 7)
def down(left: int) -> int:
    decreases(left)
    if left == 0:
        return 7
    return down(left - 1)""",
            ("down(left - 1)", "down(left)"),
            tuple(((n,), 7, None) for n in steps),
            down,
            "test",
        ),
        ProgramCase(
            "descend",
            "recursion",
            stack,
            "descend",
            "//tests/config:in_main_finishes",
            descend,
            "The inductive return is zero, so Python simplifies its division by two. Compare with original division on the machine. Stack size is outside this claim.",
            """@requires(lambda depth: 0 <= depth < 4294967296)
@ensures(lambda result: result == 0)
def descend(depth: int) -> int:
    decreases(depth)
    if depth == 0:
        return 0
    return descend(depth - 1)""",
            ("return 0", "return 1"),
            tuple(((n,), 0, None) for n in steps),
            descend,
        ),
        ProgramCase(
            "double_items",
            "mutation",
            reading,
            "double",
            "//tests/programs/allowing/reading:reading",
            snippet(reading, "double"),
            "Specialize Vec doubling to two bytes without wrapping. Check both final cells. The synthetic return observes their sum.",
            """@requires(lambda items: len(items) == 2)
@requires(lambda items: 0 <= items[0] < 128 and 0 <= items[1] < 128)
@ensures(lambda items, old_items: items[0] == 2 * old_items[0] and items[1] == 2 * old_items[1])
@ensures(lambda items, result: result == items[0] + items[1])
def double_items(items: list[int]) -> int:
    first = items[0]
    second = items[1]
    items[0] = 2 * first
    items[1] = 2 * second
    a = items[0]
    b = items[1]
    return a + b""",
            ("items[1] = 2 * second", "items[1] = 2 * first"),
            tuple(
                ((a, b), 2 * (a + b), (2 * a, 2 * b))
                for a, b in product((0, 1, 63, 127), repeat=2)
            ),
        ),
        ProgramCase(
            "ticket",
            "mutation",
            linear,
            "main",
            "//tests/programs/linear:linear",
            snippet(linear, "main"),
            "Project Ticket to its byte and expose the initially empty ring. Check push, remove at index zero, result and empty state. No destructor claim.",
            """@requires(lambda items: len(items) == 0)
@ensures(lambda items: len(items) == 0)
@ensures(lambda result: result == 7)
def ticket(items: list[int]) -> int:
    items.append(7)
    return items.pop(0)""",
            ("append(7)", "append(6)"),
            (((), 7, ()),),
        ),
        ProgramCase(
            "grow_rows",
            "loop_mutation",
            facts,
            "main",
            "//tests/prover/facts:facts",
            snippet(facts, "main"),
            "Project each Row to one token and observe the final length after the add_row loop. No claim about nested facts or subsequent code.",
            """@requires(lambda rows: len(rows) == 0)
@ensures(lambda rows, result: len(rows) == 3 and result == 3)
def grow_rows(rows: list[int]) -> int:
    while len(rows) < 3:
        invariant(0 <= len(rows) and 0 <= 3 - len(rows))
        decreases(3 - len(rows))
        rows.append(1)
    return len(rows)""",
            ("while len(rows) < 3", "while len(rows) < 2"),
            (((), 3, (1, 1, 1)),),
        ),
    ]
