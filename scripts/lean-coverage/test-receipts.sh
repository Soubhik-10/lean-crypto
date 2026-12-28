#!/usr/bin/env bash
# Offline API fixtures. No workflow, artifact or PR is created.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
export RUNNER_TEMP="$tmp" GITHUB_ENV="$tmp/env" GITHUB_RUN_ID=91
export GITHUB_REPOSITORY=fixture/crypto GITHUB_SERVER_URL=https://example.invalid
sha=$(git rev-parse HEAD)
export sha
fetch=scripts/lean-coverage/fetch.sh
report=scripts/lean-coverage.sh

# Attempt 2 retained v160 and library but actually reran DSA.
gh() {
    case "$*" in
        *formal.yml/runs*)
            if [[ $scenario == none ]]; then
                echo '{"workflow_runs":[]}'
            else
                printf '{"workflow_runs":[{"id":23,"status":"completed","head_branch":"main","event":"schedule","run_attempt":2,"head_sha":"%s"}]}\n' "$sha"
            fi ;;
        */jobs\?filter=all*)
            jq -n '{jobs: ([
                (if env.scenario == "stale" then "sphincs-v160 / Check 160-v1 scalar, x86 and parallel contracts"
                 else "leanSPHINCS / Check scalar, x86 and parallel contracts" end),
                "Check DSA adapter proofs and Rust trait bindings",
                "Shared Lean library and adapter models"
            ] | [ .[] as $name | (1,2) as $attempt |
                ($name | startswith("Check DSA")) as $reran |
                {name:$name, run_attempt:$attempt, conclusion:"success", completed_at:"end",
                 started_at:(if $reran then ($attempt|tostring) else "same" end)} ])}' ;;
        */artifacts\?*)
            jq -n '{artifacts: [("v160","dsa","library") | {name:("coverage-"+.),
                expired:(. == "v160" and env.scenario == "expired")} ]}' ;;
        "run download 23 "*)
            local job=${7#coverage-} dir=$9 groups
            case "$job" in
                v160) groups='["V160"]' ;;
                dsa) groups='["Dsa","Ecdsa","Facade"]' ;;
                library) groups='["NativeSha2","KeccakStream","FastKeccak","SharedShake","Cleanup"]' ;;
                *) return 1 ;;
            esac
            mkdir -p "$dir"
            if [[ $job == dsa && $scenario == retry && $dir == *-0 ]]; then
                echo incomplete > "$dir/dsa.json"
                return 1
            fi
            jq -n --arg job "$job" --argjson groups "$groups" '
                def source: {
                    V160:["sphincs/src/wots/core.rs","recover_window"],
                    Dsa:["ml-dsa/src/native/polynomial.rs","sample_mask"],
                    Ecdsa:["ecdsa/src/api.rs","verify"],
                    Facade:["crypto/src/ecdsa.rs","verify"],
                    NativeSha2:["ecdsa/src/sha2.rs","compress"],
                    KeccakStream:["keccak/src/lib.rs","keccak256"],
                    FastKeccak:["sphincs/src/hash/avx512.rs","hash"],
                    SharedShake:["shake/src/lib.rs","read"],
                    Cleanup:["shake/src/lib.rs","drop"]
                }[.];
                {schema:1, sha:env.sha, run:"23", job:$job,
                 attempt:(if $job == "dsa" and env.scenario != "stale" then "2" else "1" end),
                 required:(["LeanCrypto.parse_iff"] + [$groups[] + ".checked"]),
                 bindings:[$groups[] | [., source[], . + ".checked"]]} |
                if $job == "dsa" and env.scenario == "corrupt" then .bindings[-1][3] = "Facade.absent"
                else . end' > "$dir/$job.json" ;;
        *) return 1 ;;
    esac
}
export -f gh

load() {
    export scenario=$1
    : > "$GITHUB_ENV"
    bash "$fetch"
    while IFS= read -r line; do export "$line"; done < "$GITHUB_ENV"
}
load none
[[ $PROOF_STATUS == none ]]
base=$sha
# Scratch commits use a separate object directory and no refs or checkout.
GIT_ALTERNATE_OBJECT_DIRECTORIES=$(git rev-parse --path-format=absolute --git-path objects)
export GIT_ALTERNATE_OBJECT_DIRECTORIES
export GIT_OBJECT_DIRECTORY="$tmp/objects" GIT_INDEX_FILE="$tmp/index"
export GIT_AUTHOR_NAME=fixture GIT_COMMITTER_NAME=fixture
export GIT_AUTHOR_EMAIL=fixture@example.invalid GIT_COMMITTER_EMAIL=fixture@example.invalid
mkdir "$GIT_OBJECT_DIRECTORY"
bad=$(echo 'fn incomplete(' | git hash-object -w --stdin)
git read-tree HEAD
git update-index --add --cacheinfo "100644,$bad,crates/shake/src/broken.rs"
broken=$(git commit-tree "$(git write-tree)" -p HEAD -m broken)
fixed=$(git commit-tree 'HEAD^{tree}' -p "$broken" -m fixed)
for head in "$base" "$fixed"; do
    bash "$report" "$base" "$head" > "$tmp/report"
    grep -Fq "PR head \`$head\`" "$tmp/report"
    grep -Fq '0 added, 0 removed' "$tmp/report"
    grep -Fq 'Coverage unavailable' "$tmp/report"
    if grep -Fq '%' "$tmp/report"; then exit 1; fi
done
if bash "$report" "$base" "$broken" > "$tmp/report" 2>"$tmp/error"; then exit 1; fi
grep -Fq "$broken" "$tmp/report"
grep -Fq 'Inventory unavailable' "$tmp/report"
grep -Fq 'actions/runs/91' "$tmp/report"
grep -Fq 'cannot parse' "$tmp/error"

for failure in corrupt stale; do
    load "$failure"
    [[ $PROOF_DSA == 'Invalid or superseded receipt' ]]
    if grep -q '^dsa' "$PROOF_RECEIPTS"; then exit 1; fi
    grep -q '^library' "$PROOF_RECEIPTS"
    grep -q '^v160' "$PROOF_RECEIPTS"
done
bash "$report" "$base" "$fixed" > "$tmp/report"
grep -Fq 'Incomplete evidence' "$tmp/report"
grep -Fq 'Mapping unknown' "$tmp/report"
grep -Fq 'Checkers identified 5 definitions' "$tmp/report"
load expired
[[ $PROOF_V160 == 'Expired artifact' ]]
if grep -q '^v160' "$PROOF_RECEIPTS"; then exit 1; fi
load retry
[[ $PROOF_V160 == 'Validated attempt 1' && $PROOF_DSA == 'Validated attempt 2' ]]
[[ $PROOF_RUN == 23 && $PROOF_ATTEMPT == 2 ]]
bash "$report" "$base" "$fixed" > "$tmp/report"
grep -Fq "PR head \`$fixed\`" "$tmp/report"
grep -Fq 'actions/runs/23' "$tmp/report"
grep -Fq 'current functional evidence' "$tmp/report"
grep -Fq 'Checkers identified 8 definitions' "$tmp/report"
