#!/bin/sh
# Keep checkout paths out of Cargo package IDs in maturin's CycloneDX manifest.
set -eu
cd "$(dirname "$0")/.."
dest=${1:-dist}
mkdir -p "$dest"
dest=$(cd "$dest" && pwd -P)
stage=$(mktemp -d /tmp/pyrattle-native.XXXXXXXX)
trap 'rm -rf "$stage"' EXIT
mkdir "$stage/native"
cp -R native/Cargo.toml native/Cargo.lock native/pyproject.toml native/src native/python "$stage/native/"
ln -s "$PWD/reference" "$stage/reference"
export RUSTUP_TOOLCHAIN=1.97.1
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-3}
export PYO3_PYTHON=${PYO3_PYTHON:-"$PWD/.venv/bin/python"}
# Map paths in Rust diagnostics, including sources in the user's Cargo registry.
export RUSTFLAGS="${RUSTFLAGS:-} --remap-path-prefix=$HOME=/build --remap-path-prefix=$(cd "$stage" && pwd -P)=/src"
cd "$stage"
uvx --from 'maturin==1.16.0' maturin build --release --locked \
    --manifest-path native/Cargo.toml -i "$PYO3_PYTHON" --out "$dest"
