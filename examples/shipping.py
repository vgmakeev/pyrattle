from pyrattle_verify import ensures


@ensures(lambda result: 0 <= result <= 10)
def delivery_fee(zone: int, subtotal: int) -> int:
    match zone:
        case 1 | 2 if subtotal >= 100:
            return 0
        case 1:
            return 5
        case _:
            return 10


@ensures(lambda days, result: days is None or result == days)
@ensures(lambda days, result: days is not None or result == 3)
def delivery_days(days: int | None) -> int:
    match days:
        case None:
            return 3
        case _:
            return days
