#!/bin/sh
# Smoke-test installed wheels. This script can travel with the release artifacts.
set -eu

if [ "$#" -lt 2 ] || [ "$#" -gt 3 ]; then
    echo "Usage: $0 verifier.whl native.whl [constraints.txt]" >&2
    exit 2
fi
unset VIRTUAL_ENV PYTHONHOME PYTHONPATH PYRATTLE_ANTT_HOME PYTHONOPTIMIZE
export PYTHONNOUSERSITE=1
work=$(mktemp -d)
work=$(cd "$work" && pwd)
verify=./${1##*/}
native=./${2##*/}
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1" "$2" "$work/"
if [ "$#" = 3 ]; then
    cp "$3" "$work/constraints.txt"
    set -- --constraint constraints.txt
else
    set --
fi
if [ -n "${PYRATTLE_CHECK_EXAMPLES:-}" ]; then
    mkdir "$work/scripts" "$work/examples"
    cp "$(dirname "$0")/check-certificates.sh" "$work/scripts/"
    cp "$PYRATTLE_CHECK_EXAMPLES"/*.py "$work/examples/"
fi
cd "$work"
uv --no-config venv --python "${PYRATTLE_CHECK_PYTHON:-3.14}" venv
uv --no-config pip install --python venv/bin/python --only-binary :all: \
    "$@" "${verify}[verify,pydantic]" "$native"

# Exclude checkout tools, cargo and system command wrappers from the proof run.
export PATH="$PWD/venv/bin:/usr/bin:/bin"
python -I - <<'PY'
import importlib.util
import platform
import sys
from pathlib import Path

import pyrattle_verify
from pyrattle_verify.native import engine

bridge, lib = engine()
for location in (pyrattle_verify.__file__, bridge.__file__, lib):
    assert Path(location).resolve().is_relative_to(Path(sys.prefix).resolve()), location
assert importlib.util.find_spec("z3") is None
print(platform.system(), platform.machine(), platform.python_version())
PY

cat > rules.py <<'PY'
from typing import Annotated
from pydantic import ConfigDict, Field, validate_call
from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def distance(a: int, b: int) -> int:
    delta = a - b
    if delta < 0:
        return -delta
    return delta

@validate_call(config=ConfigDict(strict=True), validate_return=True)
def take_one(n: Annotated[int, Field(gt=0)]) -> Annotated[int, Field(ge=0)]:
    return n - 1
PY
cat > broken.py <<'PY'
from pyrattle_verify import ensures

@ensures(lambda result: result >= 0)
def broken(a: int) -> int:
    return a
PY
pyrattle check --no-cache rules.py --require-ir --json --z3 off --emit Rules.antt > good.json || {
    cat good.json >&2
    exit 1
}
code=0
pyrattle check --no-cache broken.py --require-ir --json --z3 off > bad.json || code=$?
if [ "$code" != 1 ]; then
    cat bad.json >&2
    exit 1
fi
python -I - <<'PY'
import json
from pathlib import Path
from pyrattle_verify.backend import prove

good = json.loads(Path("good.json").read_text())
bad = json.loads(Path("bad.json").read_text())
assert good["status"] == "proven" and good["ty"] == "passed", good
assert good["binding"] == "pyo3" and good["z3"] is False, good
assert good["ir_checked"] == ["distance", "take_one"] and not good["ir_unchecked"], good
assert bad["status"] == "disproven" and bad["inputs"]["a"] == bad["result"] < 0, bad
proof = prove(Path("Rules.antt").read_text(), good["declarations"])
assert proof["status"] == "proven", proof
print("Wheel checks passed including proof replay and a concrete counterexample.")
PY

if [ -f scripts/check-certificates.sh ]; then
    PYRATTLE_INSTALLED=1 PYRATTLE_Z3=off sh scripts/check-certificates.sh
fi
