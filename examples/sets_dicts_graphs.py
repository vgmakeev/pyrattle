from pyrattle_verify import ensures, requires, verified


@verified
@ensures(lambda roles, old_roles: old_roles <= roles)
@ensures(lambda roles, role: role in roles)
@ensures(lambda result: result == 1)
def grant(roles: set[str], role: str) -> int:
    if role in roles:
        return 1
    roles.add(role)
    return 1


@verified
@requires(lambda roles, role: role in roles)
@ensures(lambda roles, role: role not in roles)
@ensures(lambda result: result == 0)
def revoke(roles: set[str], role: str) -> int:
    roles.remove(role)
    return 0


@verified
@requires(lambda stock, sku, amount: sku in stock and 0 <= amount <= stock[sku])
@ensures(lambda stock, sku, result: result == stock[sku] and result >= 0)
@ensures(lambda old_stock, sku, result, amount: result + amount == old_stock[sku])
def reserve(stock: dict[str, int], sku: str, amount: int) -> int:
    stock[sku] = stock[sku] - amount
    return stock[sku]


@verified
@requires(lambda nodes, u, v: u in nodes and v in nodes)
@requires(lambda rank, u, v: u in rank and v in rank and rank[u] < rank[v])
@ensures(lambda nodes, u, v: u in nodes and v in nodes)
@ensures(lambda rank, u, v: rank[u] < rank[v])
@ensures(lambda outgoing, v: v in outgoing)
@ensures(lambda result, rank, v: result == rank[v])
def add_edge(
    nodes: set[int], outgoing: set[int], rank: dict[int, int], u: int, v: int
) -> int:
    if v not in outgoing:
        outgoing.add(v)
    return rank[v]
