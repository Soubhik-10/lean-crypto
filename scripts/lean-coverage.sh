#!/usr/bin/env bash
# Usage: bash scripts/lean-coverage.sh BASE HEAD
set -euo pipefail

head=$(git rev-parse --verify --end-of-options "$2^{commit}")
base=$(git merge-base -- "$1" "$head")
cargo run --quiet --locked --manifest-path scripts/lean-coverage/Cargo.toml -- "$base" "$head"

if [[ -n ${GITHUB_REPOSITORY:-} ]]; then
    root="$GITHUB_SERVER_URL/$GITHUB_REPOSITORY/blob/$(git rev-parse HEAD)"
    printf '\n[Function-to-theorem map](%s/scripts/lean-coverage/contracts.txt) · [Counting rules](%s/.github/ci.md#rust-formal-verification-coverage)\n' "$root" "$root"
fi
