#!/usr/bin/env bash
# Shared by the Linux quality job and the manual benchmark check.
set -euo pipefail
shopt -s nullglob
for script in scripts/*.sh benchmarks/*.sh benchmarks/suite/*.sh benchmarks/prover/*.sh; do
    bash -n "$script"
done

failed=0
# Cargo fingerprints target-cpu=native literally, not the detected CPU features.
# Keep those artifacts outside restored caches shared by different runner CPUs.
native_build=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/benchmark-adapters.XXXXXXXX")
for cpu in x86-64 native; do
    export RUSTFLAGS="-C target-cpu=$cpu"
    if [[ $cpu == native ]]; then
        export CARGO_TARGET_DIR="$native_build/cargo"
    fi
    echo "::group::$cpu"
    bash benchmarks/suite/test_setup.sh || failed=1
    bash benchmarks/run.sh plan --targets native --hashing portable --recovery k256 --groups ecrecover > /dev/null || failed=1
    bash benchmarks/compare.sh verifier plan > /dev/null || failed=1
    cargo +1.97.1 clippy --locked --profile bench --manifest-path benchmarks/evm2/Cargo.toml \
        --bench matrix --no-default-features -- -D warnings || failed=1
    cargo +1.97.1 test --locked --release -p lean-sphincs --test leanvm || failed=1
    echo "::endgroup::"
done

VERIFIER_BUILD="$native_build/verifier" RUSTFLAGS='-C target-cpu=native' \
    bash benchmarks/compare.sh verifier --hashing portable \
    --passes 1 --rounds 1 --iterations 1 --session "$RUNNER_TEMP/verifier-smoke"
exit "$failed"
