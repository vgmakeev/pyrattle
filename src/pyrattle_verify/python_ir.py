"""Closed instructions for the Python checker. No executable AST nodes.

Operator classes are tags shared with Term. Scalar expressions have no effects.
Calls, allocations and possibly failing list accesses occur at statement boundaries.
"""

import ast
from dataclasses import dataclass

from .schemas import Layout
from .source_expression import SourceExpression


@dataclass(frozen=True)
class Read:
    name: str
    lineno: int


@dataclass(frozen=True)
class Sum:
    owner: Read


@dataclass(frozen=True)
class Length:
    owner: Read


@dataclass(frozen=True)
class Arithmetic:
    left: "Scalar"
    op: type[ast.operator]
    right: "Scalar"


@dataclass(frozen=True)
class Presence:
    owner: Read
    key: str | None  # None tests an optional integer


@dataclass(frozen=True)
class Item:
    owner: Read
    key: int | str


type Scalar = int | Read | Sum | Length | Arithmetic | Presence | Item


@dataclass(frozen=True)
class Compare:
    left: Scalar
    op: type[ast.cmpop]
    right: Scalar


@dataclass(frozen=True)
class Negate:
    value: "Decision"


@dataclass(frozen=True)
class Junction:
    conjunction: bool
    parts: "tuple[Decision, ...]"
    lineno: int


@dataclass(frozen=True)
class Universal:
    owner: str
    claim: Compare
    lower: Scalar | None = None
    upper: Scalar | None = None


@dataclass(frozen=True)
class Exists:
    query: Universal
    counterexample: bool = False


type Decision = bool | Compare | Negate | Junction | Exists


@dataclass(frozen=True)
class Predicate:
    names: frozenset[str]
    claims: tuple[Compare, ...]
    guarded: bool
    lineno: int
    skip_if: Compare | None = None
    exact: bool = False
    when: tuple[Compare, ...] = ()
    universals: tuple[Universal, ...] = ()
    exists: Universal | None = None
    counterexample: bool = False


@dataclass(frozen=True)
class Call:
    name: str
    args: tuple[Scalar | None, ...]
    forwarded: frozenset[str]
    lineno: int


@dataclass(frozen=True)
class Allocate:
    items: tuple[Scalar, ...]


@dataclass(frozen=True)
class Mapping:
    entries: tuple[tuple[str, Scalar], ...]


@dataclass(frozen=True)
class Index:
    owner: Read
    index: Scalar | str
    lineno: int
    default: Scalar | None = None


@dataclass(frozen=True)
class Store:
    owner: Read
    index: Scalar | str | None  # None denotes append
    value: Scalar
    lineno: int
    augmented: type[ast.operator] | None = None


@dataclass(frozen=True)
class Pop:
    owner: Read
    target: str | None
    lineno: int
    index: Scalar = -1


@dataclass(frozen=True)
class Assign:
    name: str
    value: Scalar | Call | Allocate | Mapping | Index
    lineno: int


@dataclass(frozen=True)
class Assert:
    claims: tuple[Compare, ...]
    lineno: int
    kind: str = "assertion"


@dataclass(frozen=True)
class Branch:
    test: Decision
    yes: "Block"
    no: "Block"


@dataclass(frozen=True)
class Loop:
    test: Compare
    invariant: tuple[Compare, ...]
    measure: Scalar
    body: "Block"
    writes: tuple[str, ...]
    lineno: int
    invariant_line: int
    measure_line: int
    universals: tuple[Universal, ...] = ()


@dataclass(frozen=True)
class Return:
    value: Scalar | Call | Index
    lineno: int


@dataclass(frozen=True)
class Construct:
    model: str
    values: tuple[Scalar | None, ...]
    lineno: int


@dataclass(frozen=True)
class ReturnBool:
    test: Decision
    lineno: int


@dataclass(frozen=True)
class Abort:
    lineno: int


type Block = tuple[
    Assign
    | Store
    | Pop
    | Call
    | Assert
    | Branch
    | Loop
    | Return
    | ReturnBool
    | Construct
    | Abort,
    ...,
]


@dataclass(frozen=True)
class Definition:
    name: str
    lineno: int
    first_line: int
    info: Layout
    requires: tuple[Predicate, ...]
    ensures: tuple[Predicate, ...]
    body: Block
    callees: frozenset[str]
    while_audited: bool | None = None
    source_expression: SourceExpression | None = None
    source_step: tuple[tuple[object, ...], ...] | None = None
    rank: Scalar | None = None
    direct_wp: bool = False
    result_checks: tuple[Compare, ...] = ()
