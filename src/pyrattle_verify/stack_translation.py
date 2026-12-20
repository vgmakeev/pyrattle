"""Independent one-step expression for a straight-line Python stack loop.

Use the source signature recorded by the loop audit. The interpreter uses
ordinary list operations on symbolic values instead of generating register
moves. The entry state and window width are shared with the induction.
"""

import ast

from . import python_ir as ir
from .loop_audit import statement
from .source_expression import TranslationError
from .stack_window import slot


def capture(node: ast.FunctionDef, fn: ir.Definition):
    if fn.while_audited is not True or len(node.body) < 2:
        return None
    loop = node.body[-2]
    if not isinstance(loop, ast.While):
        return None
    steps = statement(loop)[-1]
    if not all(op[0] in ("append", "pop", "assign") for op in steps):
        return None
    if not any(op[0] in ("append", "pop") for op in steps):
        return None
    return steps


def equalities(steps, head: dict[str, str], after: dict[str, str]) -> str:
    length = head["$length"]
    env = head.copy()
    width = sum(k.startswith("$tail") for k in head)
    stack = [head[slot(i)] for i in reversed(range(1, width + 1))]
    outputs = {"$length", *(slot(i) for i in range(1, width + 1))}

    def value(x):
        match x:
            case int(n):
                return f"(of_nat {n})" if n >= 0 else f"((of_nat 0) - (of_nat {-n}))"
            case ("name", name) if name in env:
                return env[name]
            case ("len", _):
                return length
            case ("index" | "item", _, int(key)) if -width <= key < 0:
                return stack[key]
            case (op, a, b) if op in (ast.Add, ast.Sub, ast.Mult):
                sign = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[op]
                text = f"({value(a)} {sign} {value(b)})"
                if len(text) > 65536:
                    raise TranslationError("stack step expression too large")
                return text
            case _:
                raise TranslationError("unsupported expression in source stack step")

    for op in steps:
        match op:
            case ("append", _, arg):
                if width:
                    stack.append(value(arg))
                    del stack[0]
                length = f"({length} + (of_nat 1))"
            case ("pop", _, *targets):
                if width:
                    top = stack.pop()
                    stack.insert(0, "(of_nat 0)")
                    for name in targets:
                        outputs.add(name)
                        env[name] = top
                elif targets:
                    raise TranslationError("lost observed stack slot")
                length = f"({length} - (of_nat 1))"
            case ("assign", name, expr):
                outputs.add(name)
                env[name] = value(expr)
            case _:
                raise TranslationError("unsupported source stack step")
    env["$length"] = length
    env.update({slot(i): x for i, x in enumerate(reversed(stack), 1)})
    outputs.update(k for k in head if head[k] != after[k] and k != "$pending")
    return "".join(
        f"let stackStep{i} : {env[name]} ≡ {after[name]} = refl in\n    "
        for i, name in enumerate(sorted(outputs))
    )
