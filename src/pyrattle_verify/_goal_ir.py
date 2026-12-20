"""The projection of proof-terms used for closed linear Python goals."""

from dataclasses import dataclass, field


@dataclass(frozen=True)
class Condition:
    binder: str
    claim: str


@dataclass(frozen=True)
class AskedGoal:
    binder: str
    claim: str
    known: None
    point: int
    advice: str
    by_default: None
    is_early: bool


@dataclass
class Asked:
    goals: list[AskedGoal] = field(default_factory=list)
    advice: str = ""


@dataclass
class Walk:
    point: int = 0


class Exprs:
    """Render only nondependent arrows and top-level proof arguments."""

    def __init__(self):
        self.names: set[str] = set()

    def fresh(self, name: str) -> str:
        if name in self.names:
            raise ValueError("duplicate proof binder")
        self.names.add(name)
        return name

    @staticmethod
    def arrow(domain: str, codomain: str) -> str:
        return f"{domain} → {codomain}"

    @staticmethod
    def lambda_(binder: str, body: str) -> str:
        return f"{binder} {body}"

    @staticmethod
    def the(name: str) -> str:
        return name

    @staticmethod
    def field(record: str, name: str) -> str:
        return f"{record}.{name}"


@dataclass
class Builder:
    exprs: Exprs = field(default_factory=Exprs)
    asked: Asked = field(default_factory=Asked)
    walk: Walk = field(default_factory=Walk)
