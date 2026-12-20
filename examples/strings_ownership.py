from dataclasses import dataclass

from pyrattle_verify import ensures, requires, verified


@dataclass(frozen=True)
class Record:
    owner_id: str
    code: str

    def __post_init__(self) -> None:
        if self.code == "":
            raise ValueError("missing code")


@dataclass(frozen=True)
class Actor:
    actor_id: str


@verified
@requires(lambda record, actor: record.owner_id == actor.actor_id)
@ensures(lambda result, actor: result == actor.actor_id)
def checked_owner(record: Record, actor: Actor) -> str:
    return record.owner_id


@verified
@ensures(lambda result: len(result) > 0)
def read_code(record: Record) -> str:
    return record.code


@verified
@requires(lambda code: len(code) >= 2)
@ensures(lambda result: result.code != "")
def register(owner: str, code: str) -> Record:
    return Record(owner, code)
