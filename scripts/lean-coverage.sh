#!/usr/bin/env bash
# Usage: bash scripts/lean-coverage.sh BASE HEAD
set -euo pipefail

head=$(git rev-parse --verify --end-of-options "$2^{commit}")
base=$(git merge-base -- "$1" "$head")
cargo run --quiet --locked --manifest-path scripts/lean-coverage/Cargo.toml -- "$base" "$head"

if [[ -n ${GITHUB_REPOSITORY:-} ]]; then
    root="$GITHUB_SERVER_URL/$GITHUB_REPOSITORY"
    rev=$(git rev-parse HEAD)
    if [[ ${PROOF_RUN:-} =~ ^[0-9]+$ ]]; then
        printf '\n[Scheduled proof run](%s/actions/runs/%s)\n' "$root" "$PROOF_RUN"
    fi
    printf '\n[Supplemental maps](%s/tree/%s/scripts/lean-coverage) · [Counting rules](%s/blob/%s/.github/ci.md#rust-formal-verification-coverage)\n' "$root" "$rev" "$root" "$rev"
fi
