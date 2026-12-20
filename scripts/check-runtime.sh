#!/bin/sh
# Install only the base wheel and exercise both runtime contract directions.
set -eu
test "$#" = 1 || { echo "usage: $0 verifier.whl" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
uv venv --python "${PYRATTLE_CHECK_PYTHON:-3.14}" "$work/venv"
uv pip install --offline --no-deps --python "$work/venv/bin/python" "$1"
"$work/venv/bin/python" -I - <<'PY'
from importlib.metadata import requires as dependencies

from pyrattle_verify import ContractError, ensures, requires

for spec in dependencies("pyrattle-verify") or ():
    if "extra ==" not in spec:
        raise SystemExit(f"Unexpected runtime dependency {spec}")


@requires(lambda x: x != 2)
@ensures(lambda result: result >= 0)
def debit(x: int) -> int:
    return x - 1


assert debit(3) == 2
for value in (2, 0):
    try:
        debit(value)
    except ContractError:
        continue
    raise SystemExit(f"Contract failed to reject {value}")
print("Base wheel passed without verification or validation dependencies.")
PY
