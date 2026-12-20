from pyrattle_verify import decreases, ensures, invariant, requires


@requires(lambda batches: batches >= 0)
@ensures(lambda batches, result: result == 3 * batches)
def pack_pairs(batches: int) -> int:
    pending = batches
    left = 0
    packed = 0
    while pending > 0:
        invariant(pending >= 0 and packed + 3 * pending == 3 * batches)
        decreases(pending)
        left = 3
        while left > 0:
            invariant(left >= 0 and packed + left + 3 * pending == 3 * batches + 3)
            decreases(left)
            if left >= 2:
                packed += 2
                left -= 2
            else:
                packed += 1
                left -= 1
        pending -= 1
    return packed
