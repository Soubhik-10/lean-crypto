#!/usr/bin/env bash
# Only the latest completed scheduled main run may supply proof receipts.
set -euo pipefail
repo="repos/$GITHUB_REPOSITORY/actions"

# Do not concatenate incomplete API responses after a transient error.
api() {
    local data delay
    for delay in 0 1 2; do
        sleep "$delay"
        if data=$(gh api --paginate "$1"); then
            printf '%s\n' "$data"
            return
        fi
    done
    return 1
}

latest() {
    # This query must not paginate back through earlier scheduled runs.
    local result delay
    for delay in 0 1 2; do
        sleep "$delay"
        if result=$(gh api "$repo/workflows/formal.yml/runs?event=schedule&branch=main&status=completed&per_page=1" |
            jq -er '.workflow_runs | if . == [] then "none" else
                .[0] | select(.event == "schedule" and .head_branch == "main" and .status == "completed")
                | [.id, .run_attempt, .head_sha] | @tsv end'); then
            if [[ $result == none || $result =~ ^[1-9][0-9]*$'\t'[1-9][0-9]*$'\t'[0-9a-f]{40}$ ]]; then
                printf '%s\n' "$result"
                return
            fi
        fi
    done
    return 1
}

if ! run=$(latest); then
    [[ ${1:-} != --latest ]] || exit 1
    echo 'PROOF_STATUS=lookup-error' >> "$GITHUB_ENV"
    exit 0
fi
if [[ $run == none ]]; then
    if [[ ${1:-} == --latest ]]; then
        echo none
    else
        echo 'PROOF_STATUS=none' >> "$GITHUB_ENV"
    fi
    exit 0
fi
read -r id attempt sha <<< "$run"
if [[ ${1:-} == --latest ]]; then
    echo "$id:$attempt"
    exit 0
fi
printf 'PROOF_SHA=%s\nPROOF_RUN=%s\nPROOF_ATTEMPT=%s\n' "$sha" "$id" "$attempt" >> "$GITHUB_ENV"
if ! git merge-base --is-ancestor "$sha" HEAD; then
    echo 'PROOF_STATUS=untrusted' >> "$GITHUB_ENV"
    exit 0
fi
if ! git cat-file -e "$sha:scripts/lean-coverage/collect.sh" 2>/dev/null; then
    echo 'PROOF_STATUS=pre-publication' >> "$GITHUB_ENV"
    exit 0
fi

dir=$(mktemp -d "$RUNNER_TEMP/coverage.XXXXXXXX")
: > "$dir/receipts"
if ! api "$repo/runs/$id/jobs?filter=all&per_page=100" > "$dir/jobs" ||
   ! api "$repo/runs/$id/artifacts?per_page=100" > "$dir/artifacts"; then
    echo 'PROOF_STATUS=metadata-error' >> "$GITHUB_ENV"
    exit 0
fi

receipt() {
    local job=$1 label=$2 groups=$3 execution artifact delay file
    # Rerunning failed jobs also assigns new job IDs to retained successes.
    # Their original execution timestamps identify the attempt that uploaded.
    if ! execution=$(jq -ser --arg label "$label" --argjson latest "$attempt" '
        [.[] | .jobs[] | select(.name == $label)] as $history |
        [$history[] | select(.run_attempt == $latest)] | select(length == 1) | .[0] as $last |
        if $last.conclusion != "success" then "Job did not succeed"
        else [$history[] | select(.started_at != null and .completed_at != null and
              .started_at == $last.started_at and .completed_at == $last.completed_at and
              .conclusion == "success") | .run_attempt] | min | select(. > 0) end
    ' "$dir/jobs"); then
        echo "Job history unavailable"
        return
    fi
    if [[ ! $execution =~ ^[1-9][0-9]*$ ]]; then
        echo "Job did not succeed"
        return
    fi
    if ! artifact=$(jq -ser --arg name "coverage-$job" '
        [.[] | .artifacts[] | select(.name == $name)] |
        if length == 0 then "Missing artifact"
        elif length != 1 then "Ambiguous artifact"
        elif .[0].expired == false then "ok" else "Expired artifact" end
    ' "$dir/artifacts"); then
        echo "Artifact metadata unavailable"
        return
    fi
    if [[ $artifact != ok ]]; then
        echo "$artifact"
        return
    fi
    for delay in 0 1 2; do
        sleep "$delay"
        file="$dir/$job-$delay/$job.json"
        if gh run download "$id" --repo "$GITHUB_REPOSITORY" --name "coverage-$job" \
               --dir "$dir/$job-$delay" >&2 && [[ -f $file ]]; then
            break
        fi
        file=
    done
    if [[ -z $file ]]; then
        echo "Download failed"
        return
    fi
    # Validate the entire document before adding any rows. Extra audited
    # namespaces (e.g. LeanCrypto) are not source bindings for this job.
    if ! jq -ser --arg sha "$sha" --arg id "$id" --arg attempt "$execution" \
        --arg job "$job" --argjson groups "$groups" '
        select(length == 1) | .[0] |
        select(.schema == 1 and .sha == $sha and .run == $id and .job == $job and .attempt == $attempt) |
        select((.required | type) == "array" and (.bindings | type) == "array") |
        .required as $required | .bindings as $bindings |
        select(all($required[]; test("^[[:alnum:]_]+(\\.[[:alnum:]_]+)+\\z"))) |
        select(all($groups[]; . as $g | any($bindings[]; .[0] == $g))) |
        select(all(.bindings[]; type == "array" and length == 4 and
            (. as [$g, $path, $name, $witness] |
                ($groups | index($g)) != null and ($required | index($witness)) != null and
                ($witness | startswith($g + ".")) and
                ($path | test("^[a-z0-9_-]+/src/([a-zA-Z0-9_]+/)*[a-zA-Z0-9_]+\\.rs\\z")) and
                ($name | test("^[a-zA-Z_][a-zA-Z0-9_]*(#[1-9][0-9]*)?\\z"))))) |
        ($required[] | select(split(".")[0] as $g | $groups | index($g)) | [$job, .] | @tsv),
        (.bindings[] | [$job] + . | @tsv)
    ' "$file" > "$dir/$job.tsv"; then
        echo "Invalid or superseded receipt"
        return
    fi
    cat "$dir/$job.tsv" >> "$dir/receipts"
    echo "Validated attempt $execution"
}

v160=$(receipt v160 'sphincs-v160 / Check 160-v1 scalar, x86 and parallel contracts' '["V160"]')
dsa=$(receipt dsa 'Check DSA adapter proofs and Rust trait bindings' '["Dsa","Ecdsa","Facade"]')
library=$(receipt library 'Shared Lean library and adapter models' \
    '["NativeSha2","KeccakStream","FastKeccak","SharedShake","Cleanup"]')
printf 'PROOF_STATUS=available\nPROOF_RECEIPTS=%s\nPROOF_V160=%s\nPROOF_DSA=%s\nPROOF_LIBRARY=%s\n' \
    "$dir/receipts" "$v160" "$dsa" "$library" >> "$GITHUB_ENV"
