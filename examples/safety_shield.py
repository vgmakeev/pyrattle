from typing import Annotated

from pydantic import Field

from pyrattle_verify import ensures, requires, verified


@verified
def remaining_percent(
    used: Annotated[int, Field(ge=0, le=100)],
) -> Annotated[int, Field(ge=0, le=100)]:
    return 100 - used


@verified
@ensures(lambda items, result: result == items[0])
def first_item(items: Annotated[list[int], Field(min_length=1)]) -> int:
    return items[0]


@verified
def add_ticket(
    queue: Annotated[list[int], Field(max_length=7)],
    ticket: Annotated[int, Field(gt=0)],
) -> Annotated[list[int], Field(min_length=1, max_length=8)]:
    queue.append(ticket)
    return queue


@verified
@requires(lambda src, amount: src[0] >= amount)
@ensures(lambda src: src[0] >= 0)
@ensures(lambda src, old_src, amount: src[0] == old_src[0] - amount)
@ensures(lambda dst, old_dst, amount: dst[0] == old_dst[0] + amount)
@ensures(lambda src, dst, old_src, old_dst: src[0] + dst[0] == old_src[0] + old_dst[0])
@ensures(lambda result, dst: result == dst[0])
def transfer_between(
    src: Annotated[list[int], Field(min_length=1)],
    dst: Annotated[list[int], Field(min_length=1)],
    amount: Annotated[int, Field(gt=0)],
) -> int:
    src[0] -= amount
    dst[0] += amount
    return dst[0]


@verified
def available_percent(
    used: Annotated[int, Field(ge=0, le=100)],
) -> Annotated[int, Field(ge=0, le=100)]:
    return remaining_percent(used)


@verified
@requires(lambda src, amount: src[0] >= amount)
@ensures(
    lambda dst, old_dst, amount, result: (
        result == dst[0] and dst[0] == old_dst[0] + amount
    )
)
@ensures(lambda src, old_src, amount: src[0] == old_src[0] - amount)
def move_funds(
    src: Annotated[list[int], Field(min_length=1)],
    dst: Annotated[list[int], Field(min_length=1)],
    amount: Annotated[int, Field(gt=0)],
) -> int:
    return transfer_between(src, dst, amount)
