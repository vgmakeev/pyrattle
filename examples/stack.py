from pyrattle_verify import ensures, requires


@ensures(lambda result, value: result == value + 1)
def pop_latest(value: int) -> int:
    stack = [value]
    alias = stack
    alias.append(value + 1)
    return stack.pop()


@requires(lambda stack: len(stack) == 2)
@ensures(lambda stack, old_stack: len(stack) == len(old_stack) - 1)
@ensures(lambda stack, old_stack: stack[0] == old_stack[0])
@ensures(lambda result, old_stack: result == old_stack[-1])
def take_top(stack: list[int]) -> int:
    return stack.pop()


@requires(lambda stack: len(stack) == 2)
@ensures(lambda stack, old_stack: len(stack) == len(old_stack))
@ensures(lambda stack, old_stack: stack[0] == old_stack[0])
@ensures(lambda stack, value: stack[-1] == value)
@ensures(lambda result, old_stack: result == old_stack[-1])
def swap_top(stack: list[int], value: int) -> int:
    alias = stack
    previous = alias.pop()
    stack.append(value)
    return previous
