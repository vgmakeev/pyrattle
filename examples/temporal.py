from datetime import UTC, date, datetime, timedelta
from typing import Self

from pydantic import BaseModel, ConfigDict, model_validator

from pyrattle_verify import ensures, requires, verified


class BookingWindow(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    start: date
    end: date

    @model_validator(mode="after")
    def ordered(self) -> Self:
        if self.start > self.end:
            raise ValueError("reversed interval")
        return self


class Subscription(BaseModel):
    model_config = ConfigDict(strict=True, frozen=True)
    start: datetime
    end: datetime

    @model_validator(mode="after")
    def utc_interval(self) -> Self:
        if self.start.tzinfo is not UTC:
            raise ValueError("expected UTC start")
        if self.end.tzinfo is not UTC:
            raise ValueError("expected UTC end")
        if self.start > self.end:
            raise ValueError("negative subscription period")
        return self


@verified
@requires(lambda window, days: 0 <= days <= (date.max - window.end).days)
@ensures(
    lambda window, result: result.start == window.start and result.end >= window.end
)
@ensures(lambda window, days, result: (result.end - window.end).days == days)
def extend_window(window: BookingWindow, days: int) -> BookingWindow:
    return BookingWindow(start=window.start, end=window.end + timedelta(days=days))


@verified
@requires(lambda first, second: first.start <= second.start)
@ensures(lambda first, second, result: result == (first.end < second.start))
def windows_disjoint(first: BookingWindow, second: BookingWindow) -> bool:
    return first.end < second.start


@verified
@requires(lambda expiry: expiry <= datetime(9999, 1, 1, tzinfo=UTC))
@requires(lambda period: timedelta(0) <= period <= timedelta(days=364))
@ensures(
    lambda expiry, result, period: (
        result.start == expiry and result.end - expiry == period
    )
)
def renew(expiry: datetime, period: timedelta) -> Subscription:
    return Subscription(start=expiry, end=expiry + period)
