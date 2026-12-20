#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
./scripts/setup-reference.sh
pkg=native/python/pyrattle_antt
mkdir -p "$pkg/lib" .toolchain/python
cp -RL reference/rattle/antt/lib/. "$pkg/lib/"
cp reference/rattle/antt/LICENSE "$pkg/ANTT_LICENSE"
cp reference/rattle/antt/NOTICE.md "$pkg/ANTT_NOTICE.md"
cp reference/rattle/rattle/LICENSE "$pkg/ANTT_RATTLE_LICENSE"
cp reference/rattle/rattle/NOTICE "$pkg/ANTT_RATTLE_NOTICE"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
./scripts/build-antt-wheel.sh "$out"
uv pip install --target .toolchain/python --reinstall --no-deps "$out"/*.whl
mkdir -p dist
cp "$out"/*.whl dist/
