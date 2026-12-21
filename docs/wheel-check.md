# Testing PyRattle wheels outside a checkout

The [wheel check](../scripts/check-wheel.sh) needs `uv`, a compatible CPython interpreter, the verifier wheel and the matching platform wheel for AnTT. It accepts an optional constraints file. A packaged installation runs without a Rust toolchain, a Rattle source checkout, a standalone AnTT executable or Z3.

## Run the check on a target host

Place the script and the two wheels in an empty directory. With the constraints file from the build host, run the following command.

```sh
sh check-wheel.sh pyrattle_verify-*.whl pyrattle_antt-*.whl constraints.txt
```

Omit the third argument to resolve the declared dependency ranges. The default interpreter is Python 3.14. Set `PYRATTLE_CHECK_PYTHON` to select a compatible interpreter. Set `UV_OFFLINE=1` when the interpreter and dependency wheels are already cached. Without the cache, allow `uv` to fetch the dependencies.

The script creates a fresh temporary virtual environment, clears Python path and AnTT overrides, and allows binary distributions only. It verifies that the installed verifier, binding and AnTT library resolve inside this environment. It then runs the installed CLI against embedded fixtures.

- `distance` and `take_one` must pass strict IR checking through PyO3 with ty and no Z3.
- `broken` must return exit code 1 and a negative input matching the reported result.
- A fresh process must recheck the emitted AnTT proof using the installed backend. This tests replay with the same kernel implementation.

To replay the complete acceptance set against installed wheels, keep `check-certificates.sh` next to `check-wheel.sh` and set `PYRATTLE_CHECK_EXAMPLES` to the directory containing the example Python files. The script copies only the named fixtures and the acceptance script into the temporary environment. For example, in a configured checkout with wheels for one platform, run the following command.

```sh
PYRATTLE_CHECK_EXAMPLES=examples scripts/check-wheel.sh dist/pyrattle_verify-*.whl dist/pyrattle_antt-*.whl
```

The script removes its temporary environment on exit. It performs a smoke test. The full source test suite and the platform compatibility matrix remain separate checks.

## Prepare the artifacts on a build host

Run in a checkout with the pinned Rattle reference and native library assets staged as in [setup-antt.sh](../scripts/setup-antt.sh). That setup script installs a development binding into `.toolchain`. To build wheels without reinstalling it, use the following commands after staging the assets. The output directory is fresh to avoid mixing versions.

```sh
out=$(mktemp -d)
export PYO3_PYTHON="$(uv python find 3.14)"
uv build --wheel --out-dir "$out"
./scripts/build-antt-wheel.sh "$out"
./scripts/check-runtime.sh "$out"/pyrattle_verify-*.whl
uv export --frozen --no-dev --extra verify --extra pydantic \
    --no-emit-project --no-hashes > "$out/constraints.txt"
cp scripts/check-wheel.sh "$out/"
(cd "$out" && sh check-wheel.sh pyrattle_verify-*.whl pyrattle_antt-*.whl constraints.txt)
```

The exported constraints pin dependency versions. They do not authenticate wheel contents. The AnTT wheel bundles native code, libraries and upstream notices. Rebuild it when the pinned revision, binding or target platform changes.

## Build and replay scope

The [native build script](../scripts/build-antt-wheel.sh) stages the binding under a temporary directory and remaps Rust source paths. This keeps the checkout and Cargo home out of diagnostics and lets maturin generate its CycloneDX component IDs relative to a disposable build location. The manifest can contain the temporary path, so wheel hashes may vary between builds. The [byte comparison](ir-rules.md#coverage-and-trust) concerns the standalone proof artifact.

The [release profile](../native/Cargo.toml) keeps integer overflow checks enabled. The verifier wheel includes the project license and notice plus the upstream Rattle notices. The native wheel includes the AnTT and Rattle notices staged by the setup script.

The [current acceptance set](ir-rules.md#coverage-and-trust) has 51 modules. For extended replay set `PYRATTLE_CHECK_EXAMPLES` and use both scripts from the same revision. Build outputs and constraints are local artifacts. Generate a fresh set for each target.

An earlier Linux x86-64 smoke test exercised an 11-module suite on Debian under QEMU. This historical run provides no native x86-64 result or Linux coverage for the expanded suite.

## Automated releases and one-command `uvx`

The [release workflow](../.github/workflows/release.yml) runs on version tags (`v*`) or manual dispatch. It builds:

- `pyrattle-verify` (`py3-none-any` wheel and source archive), verified by `scripts/check-runtime.sh`,
- `pyrattle-antt` (`cp312-abi3` native wheels) on `macos-15` (arm64) and Linux `manylinux_2_28` (`x86_64` and `aarch64`), each smoke-tested with `PYRATTLE_CHECK_EXAMPLES=examples scripts/check-wheel.sh`,
- a cross-platform `wp-all.antt` bundle checked byte-for-byte (`cmp`) across all three targets, plus `SHA256SUMS.txt`.

Once a release tag is published on GitHub, run PyRattle without Rust or a checkout using `uvx`:

```sh
uvx --python 3.14 \
  --find-links https://github.com/vgmakeev/pyrattle/releases/expanded_assets/v0.1.8 \
  --from 'pyrattle-verify[verify]' --with pyrattle-antt \
  pyrattle demo --out my-check
```

To enable PyPI Trusted Publishing in the same workflow, configure the `pypi` GitHub environment on `pyrattle-verify` and `pyrattle-antt` and set repository variable `PYRATTLE_PUBLISH_PYPI=true`.
