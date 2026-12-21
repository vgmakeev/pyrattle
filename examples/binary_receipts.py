from dataclasses import dataclass
from typing import Annotated, Protocol

from pydantic import BaseModel, ConfigDict, Field

from pyrattle_verify import ensures, requires, verified


@dataclass(frozen=True)
class Packet:
    digest: bytes


class Receipt(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    digest: bytes
    stage: int


class Handoff(Protocol):
    stage: int
    digest: bytes

    @requires(lambda self, digest: self.digest == digest)
    @ensures(lambda self, old_self: self.stage == old_self.stage + 1)
    @ensures(lambda self, digest: self.digest == digest)
    def advance(self, digest: bytes) -> None: ...


@verified
@ensures(lambda data, result: result == data.startswith(b"PR\x00"))
def has_header(data: bytes) -> bool:
    return data.startswith(b"PR\x00")


@verified
@requires(lambda packet, expected: packet.digest == expected)
@ensures(lambda result, expected: result == expected)
def checked_digest(
    packet: Packet, expected: Annotated[bytes, Field(min_length=1, max_length=64)]
) -> bytes:
    return packet.digest


@verified
@requires(lambda port, packet: port.digest == packet.digest)
@ensures(lambda port, old_port: port.stage == old_port.stage + 2)
@ensures(lambda port, result: result.stage == port.stage)
@ensures(lambda result, packet: result.digest == packet.digest)
def handoff(port: Handoff, packet: Packet) -> Receipt:
    port.advance(packet.digest)
    port.advance(packet.digest)
    return Receipt(digest=port.digest, stage=port.stage)
