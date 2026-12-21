"""Scalar views of verified IR for the audit witness search, never for proof."""

from dataclasses import replace

from . import python_ir as ir
from .schemas import Column
from .symbolic import Function, prepare_inputs


def _view(node):
    view = Function(node)
    prepare_inputs(view)
    return view


def views(fn: Function):
    """Split an integer-record consumer by variant, or a constructor by field."""
    node, info = fn.node, fn.info
    plan = info.union
    if plan and plan.owner != "result":
        for kind, scalar in plan.cases.items():
            if scalar is None:
                continue
            owner = plan.owner
            columns = {f"{owner}.{field}": Column() for field in plan.fields[kind]}
            layout = replace(
                info,
                union=None,
                parameters=info.parameters | {owner: kind},
                columns=info.columns | columns,
                records={owner: kind},
            )
            guard = ir.Predicate(
                frozenset({owner}), tuple(plan.guards[kind]), False, node.lineno
            )
            branch = replace(
                node,
                info=layout,
                requires=(*node.requires, guard),
                body=(ir.Return(scalar, node.lineno),),
            )
            yield f"{owner}: {kind}", _view(branch)
    elif (
        info.result_model
        and not info.ports
        and node.body
        and isinstance(last := node.body[-1], ir.Construct)
    ):
        for field, value in zip(info.result_fields, last.values, strict=True):
            if value is None:
                continue
            projection = replace(
                node,
                info=replace(info, result_model=None),
                body=(*node.body[:-1], ir.Return(value, last.lineno)),
            )
            yield f"result.{field}", _view(projection)
    else:
        yield "", fn


def inline_scalar_calls(fn, helpers):
    """Substitute one-hop, pure scalar return expressions for witness search.

    Only local helpers with the same verified definition on both sides are
    eligible. Never inline recursion, protocol calls, arbitrary AST or effects.
    """
    if not fn.node.callees:
        return fn
    body = []
    for stmt in fn.node.body:
        if isinstance(stmt, (ir.Return, ir.Assign)) and isinstance(stmt.value, ir.Call):
            call = stmt.value
            helper = helpers.get(call.name)
            if (
                helper is None
                or helper.name == fn.node.name
                or helper.callees
                or helper.info.division
                or helper.info.ports
                or helper.info.records
                or len(call.args) != len(helper.info.parameters)
                or any(t != "int" for t in helper.info.parameters.values())
                or any(arg is None for arg in call.args)
                or not helper.body
                or not isinstance(helper.body[-1], ir.Return)
                or not all(isinstance(step, ir.Assert) for step in helper.body[:-1])
            ):
                return fn
            args = dict(zip(helper.info.parameters, call.args, strict=True))
            value = _substitute(helper.body[-1].value, args)
            if value is None:
                return fn
            stmt = replace(stmt, value=value)
        elif isinstance(stmt, (ir.Call, ir.Loop, ir.Branch)):
            return fn
        body.append(stmt)
    return _view(
        replace(fn.node, body=tuple(body), callees=frozenset(), direct_wp=True)
    )


def _substitute(expr, args):
    if isinstance(expr, int):
        return expr
    if isinstance(expr, ir.Read):
        return args.get(expr.name)
    if isinstance(expr, ir.Arithmetic):
        left, right = _substitute(expr.left, args), _substitute(expr.right, args)
        if left is not None and right is not None:
            return replace(expr, left=left, right=right)
    return None
