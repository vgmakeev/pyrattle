#!/bin/sh
# Run the complete public suite, including the optional solver checks.
set -eu
cd "$(dirname "$0")/.."
uv run --no-sync pytest -q -rs
