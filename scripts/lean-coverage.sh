#!/usr/bin/env bash
# Usage: bash scripts/lean-coverage.sh BASE HEAD
set -euo pipefail

revision() {
    if [[ $1 =~ ^[0-9a-f]{40}$ ]]; then
        echo "$1"
    else
        git rev-parse --verify --end-of-options "$1^{commit}" || echo unavailable
    fi
}
tip=$(revision "$1")
head=$(revision "$2")
base=$(git merge-base -- "$tip" "$head" 2>/dev/null || echo unavailable)
printf '### Rust formal verification coverage\n\n'
printf 'PR head `%s` · Base tip `%s`  \n' "$head" "$tip"
printf 'Comparison merge base `%s` · Refreshed %s\n\n' "$base" "$(date -u +'%Y-%m-%d %H:%M:%S UTC')"

if [[ -n ${GITHUB_REPOSITORY:-} ]]; then
    root="$GITHUB_SERVER_URL/$GITHUB_REPOSITORY"
    if [[ ${GITHUB_RUN_ID:-} =~ ^[0-9]+$ ]]; then
        printf '[Reporter run](%s/actions/runs/%s) · ' "$root" "$GITHUB_RUN_ID"
    fi
    rev=$(git rev-parse HEAD)
    printf '[Supplemental maps](%s/tree/%s/scripts/lean-coverage) · [Counting rules](%s/blob/%s/.github/ci.md#rust-formal-verification-coverage)\n\n' "$root" "$rev" "$root" "$rev"
    if [[ ${PROOF_RUN:-} =~ ^[0-9]+$ && ${PROOF_SHA:-} =~ ^[0-9a-f]{40}$ ]]; then
        printf '[Scheduled proof run](%s/actions/runs/%s) · Proof revision `%s`\n\n' "$root" "$PROOF_RUN" "$PROOF_SHA"
    fi
fi

case ${PROOF_STATUS:-} in
    none) echo 'No completed scheduled main run was found.' ;;
    lookup-error) echo 'The scheduled run lookup failed.' ;;
    untrusted) echo 'The scheduled revision is outside this main checkout.' ;;
    pre-publication) echo 'This run predates publication of coverage receipts.' ;;
    metadata-error) echo 'Scheduled job or artifact metadata could not be loaded.' ;;
    available)
        printf 'leanSPHINCS — %s · DSA — %s · Library — %s\n' "$PROOF_V160" "$PROOF_DSA" "$PROOF_LIBRARY"
        ;;
esac
echo

if [[ $base != unavailable ]] &&
   report=$(cargo run --quiet --locked --manifest-path scripts/lean-coverage/Cargo.toml -- "$base" "$head"); then
    printf '%s\n' "$report"
else
    echo '**Inventory unavailable.** Could not compare the Rust sources.'
    exit 1
fi
