#!/usr/bin/env bash
# Read only a scheduled default-branch run, never artifacts from PR workflows.
set -euo pipefail
repo="repos/$GITHUB_REPOSITORY/actions"
run=$(gh api "$repo/workflows/formal.yml/runs?event=schedule&branch=main&status=completed&per_page=1" \
    --jq '.workflow_runs[0] | select(.event == "schedule" and .head_branch == "main") | [.id, .head_sha] | @tsv')
[[ -n "$run" ]] || exit 0
read -r id sha <<< "$run"
[[ $id =~ ^[0-9]+$ && $sha =~ ^[0-9a-f]{40}$ ]]
git merge-base --is-ancestor "$sha" HEAD || exit 0
dir="$RUNNER_TEMP/coverage"
mkdir -p "$dir"
: > "$dir/receipts"
jobs=$(gh api "$repo/runs/$id/jobs?filter=latest&per_page=100")
artifacts=$(gh api "$repo/runs/$id/artifacts?per_page=100")
for job in v160 dsa library; do
    case "$job" in
        v160) label='sphincs-v160 / ' ;;
        dsa) label='Check DSA adapter proofs and Rust trait bindings' ;;
        library) label='Shared Lean library and adapter models' ;;
    esac
    # A failed historical job must not invalidate successful live jobs.
    attempt=$(jq -r --arg prefix "$label" '.jobs[] | select(.name | startswith($prefix))
        | select(.conclusion == "success") | .run_attempt' <<< "$jobs")
    [[ $attempt =~ ^[0-9]+$ ]] || continue
    jq -e --arg name "coverage-$job" 'any(.artifacts[]; .name == $name and (.expired | not))' \
        <<< "$artifacts" > /dev/null || continue
    gh run download "$id" --repo "$GITHUB_REPOSITORY" --name "coverage-$job" --dir "$dir/$job"
    jq -er --arg sha "$sha" --arg id "$id" --arg attempt "$attempt" --arg job "$job" '
        # A failed-job retry keeps previously successful jobs and their artifacts.
        if .schema != 1 or .sha != $sha or .run != $id or .job != $job
           or (.attempt | tonumber) < 1 or (.attempt | tonumber) > ($attempt | tonumber)
        then error("wrong proof receipt " + $job) else . end |
        (.required[] | [$job, .] | @tsv), (.bindings[] | [$job] + . | @tsv)
    ' "$dir/$job/$job.json" >> "$dir/receipts"
done
printf 'PROOF_SHA=%s\nPROOF_RUN=%s\nPROOF_RECEIPTS=%s\n' "$sha" "$id" "$dir/receipts" >> "$GITHUB_ENV"
