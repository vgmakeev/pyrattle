from dataclasses import dataclass

from pyrattle_verify import ensures, requires, verified


@dataclass(frozen=True)
class LineItem:
    price: int
    qty: int

    def __post_init__(self) -> None:
        if self.price < 0:
            raise ValueError("negative price")
        if self.qty <= 0:
            raise ValueError("invalid quantity")


@verified
@requires(lambda items: all(item.price >= 0 and item.qty > 0 for item in items))
@ensures(lambda result: result >= 0)
@ensures(lambda items, result: result == sum(item.price * item.qty for item in items))
def cart_subtotal(items: list[LineItem]) -> int:
    return sum(item.price * item.qty for item in items)


@verified
@requires(lambda price, qty: price >= 0 and qty > 0)
@ensures(lambda items, old_items: len(items) == len(old_items) + 1)
@ensures(lambda items: all(item.price >= 0 and item.qty > 0 for item in items))
@ensures(
    lambda old_items, price, qty, result: (
        result == sum(item.price * item.qty for item in old_items) + price * qty
    )
)
def add_line_item(items: list[LineItem], price: int, qty: int) -> int:
    items.append(LineItem(price, qty))
    return sum(item.price * item.qty for item in items)


@verified
@requires(lambda items, price, qty: len(items) > 0 and price >= 0 and qty > 0)
@ensures(lambda items, old_items: len(items) == len(old_items))
@ensures(
    lambda old_items, price, qty, result: (
        result
        == sum(item.price * item.qty for item in old_items)
        - old_items[-1].price * old_items[-1].qty
        + price * qty
    )
)
def replace_last_item(items: list[LineItem], price: int, qty: int) -> int:
    items[-1] = LineItem(price, qty)
    return sum(item.price * item.qty for item in items)
