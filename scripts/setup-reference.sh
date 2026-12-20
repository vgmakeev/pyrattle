#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
rev=3237c1496bb7566637d2bacf51c67d8c984d4e56
if [ ! -e reference/rattle ]; then
    mkdir -p reference
    git init -q reference/rattle
    git -C reference/rattle remote add origin https://github.com/anthropics/rattle.git
    git -C reference/rattle sparse-checkout set antt rattle skills
    git -C reference/rattle fetch --depth=1 --filter=blob:none origin "$rev"
    git -C reference/rattle checkout --detach FETCH_HEAD
fi
python3 -c 'from scripts.rattle_port.upstream import audit; print(audit(), "upstream AnTT modules verified")'
