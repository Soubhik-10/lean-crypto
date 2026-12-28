#!/usr/bin/env bash
# Only default-branch code runs here. Never check out a PR or load its config.
set -uo pipefail

github() { timeout 40 gh api "$@"; }
latest() { bash scripts/lean-coverage/fetch.sh --latest; }
render() { bash scripts/lean-coverage.sh "$@"; }

# Buffer whole responses. Failed pagination must never look like a missing marker.
retry() {
    local attempt response
    for attempt in 1 2 3; do
        if response=$("$@"); then
            printf '%s\n' "$response"
            return 0
        fi
        sleep "$attempt"
    done
    return 1
}

revision() {
    retry github "$repo/pulls/$1" | jq -er --argjson pr "$1" '
        select(.number == $pr) |
        if .state == "closed" then "closed"
        elif .state == "open" and ([.base.sha,.head.sha] | all(test("^[0-9a-f]{40}$")))
        then [.base.sha,.head.sha,(.base.ref | @base64)] | @tsv
        else error("invalid PR revision") end'
}

markers() {
    retry github --paginate "$repo/issues/$1/comments?per_page=100" |
        jq -sr --arg stamp "$2" '
          [.[][] | select(.user.login == "github-actions[bot]" and .user.type == "Bot" and
             ((.body // "") | startswith("<!-- lean-coverage-report -->")))] | sort_by(.id) |
          .[] | [.id, (.body | contains($stamp))] | @tsv'
}

fetch_pr() {
    retry git fetch --quiet --no-tags --no-recurse-submodules origin "refs/pull/$1/head" >/dev/null || return 1
    [[ $(git rev-parse FETCH_HEAD) == "$3" ]] || return 2
    git cat-file -e "$2^{commit}" 2>/dev/null ||
        retry git fetch --quiet --no-tags --no-recurse-submodules origin "$2" >/dev/null
}

# Each attempt starts with fresh PR and marker reads. In particular, an
# ambiguous POST response must never lead straight to a second POST.
publish() {
    local pr=$1 report="$RUNNER_TEMP/report-$1.md" before after base head
    local attempt mode stamp rows id match duplicate current wrote=false
    for attempt in 1 2 3; do
        if (( attempt > 1 )); then sleep "$attempt"; fi
        reason="cannot read PR"
        before=$(revision "$pr") || return 1
        if [[ $before == closed ]]; then reason=closed; return 2; fi
        read -r base head _ <<< "$before"
        if [[ -n ${NUMBER:-} ]] &&
           [[ (-n ${EVENT_HEAD:-} && $EVENT_HEAD != "$head") ||
              (-n ${EVENT_BASE:-} && $EVENT_BASE != "$base") ]]; then
            echo "PR #$pr event superseded. Refreshing the current revision."
        fi
        mode=$setup
        fetch_pr "$pr" "$base" "$head"
        case $? in
            0) ;;
            2) reason="head moved during fetch"; continue ;;
            *) mode=fetch-error ;;
        esac
        reason="cannot render report"
        # The reporter emits a complete error comment on a parse failure.
        # Ask for its setup fallback if it could not produce any comment.
        render "$base" "$head" ${mode:+"$mode"} > "$report" || mode=inventory-error
        if [[ ! -s $report ]]; then
            render "$base" "$head" "$mode" > "$report" || return 1
        fi
        [[ $(head -n 1 "$report") == '<!-- lean-coverage-report -->' ]] || return 1
        # Ignore changes to the refresh time alone. Include the base branch
        # because a retarget can keep the same base commit.
        stamp=$(printf '%s\n' "$before" "$proof" "$reporter" "$mode" "$availability" | sha256sum)
        stamp="<!-- lean-coverage-state ${stamp%% *} -->"
        printf '\n%s\n' "$stamp" >> "$report" || return 1
        reason="cannot list comments"
        rows=$(markers "$pr" "$stamp") || return 1
        read -r id match <<< "$rows"
        reason="cannot confirm proof revision"
        # A lookup error publishes only an unavailable status, with no evidence.
        if [[ ${PROOF_STATUS:-} != lookup-error ]]; then
            current=$(latest) || return 1
            if [[ $current != "$proof" ]]; then
                reason="superseded by a different scheduled run"
                return 2
            fi
        fi
        reason="cannot recheck PR"
        after=$(revision "$pr") || return 1
        if [[ $after == closed ]]; then reason=closed; return 2; fi
        if [[ $before != "$after" ]]; then reason="head or base moved"; continue; fi
        if [[ $match != true ]]; then
            wrote=true
            if [[ -n $id ]]; then
                reason="cannot update comment"
                github --silent --method PATCH "$repo/issues/comments/$id" -F "body=@$report" || continue
            else
                reason="cannot create comment"
                github --silent --method POST "$repo/issues/$pr/comments" -F "body=@$report" || continue
                # Reconcile a simultaneous first write, keeping the oldest marker.
                rows=$(markers "$pr" "$stamp") || continue
                read -r id match <<< "$rows"
                [[ $match == true ]] || continue
            fi
        fi
        reason="cannot reconcile duplicate comments"
        while read -r duplicate _; do
            if [[ -n $duplicate && $duplicate != "$id" ]]; then
                github --silent --method DELETE "$repo/issues/comments/$duplicate" || continue 2
                wrote=true
            fi
        done <<< "$rows"
        if [[ -n $mode ]]; then reason="reported $mode"; return 1; fi
        if ! "$wrote"; then reason="already current"; return 2; fi
        reason=refreshed
        return 0
    done
    return 1
}

main() {
    local repo="repos/$GITHUB_REPOSITORY" pr pulls reason reporter proof=none
    local selected=0 refreshed=0 skipped=0 failed=0 setup=
    local availability="${PROOF_STATUS:-} ${PROOF_V160:-} ${PROOF_DSA:-} ${PROOF_LIBRARY:-}"
    if [[ -n ${PROOF_RUN:-} ]]; then proof="$PROOF_RUN:$PROOF_ATTEMPT"; fi
    reporter=$(git rev-parse HEAD) || return 1
    if [[ -n ${NUMBER:-} ]]; then
        [[ $NUMBER =~ ^[1-9][0-9]*$ ]] || { echo "::error::Invalid PR number"; return 1; }
        pulls=$NUMBER
    else
        echo "Reconciling every open PR for $GITHUB_EVENT_NAME."
        pulls=$(retry github --paginate "$repo/pulls?state=open&per_page=100" |
            jq -sr '[.[][] | .number] | unique[]') || { echo "::error::Cannot list PRs"; return 1; }
    fi
    if [[ -n $pulls ]]; then rustup toolchain install 1.97.1 --profile minimal || setup=inventory-error; fi
    while read -r pr; do
        [[ -n $pr ]] || continue
        [[ $pr =~ ^[1-9][0-9]*$ ]] || return 1
        ((selected+=1))
        publish "$pr"
        case $? in
            0) ((refreshed+=1)) ;;
            2) ((skipped+=1)) ;;
            *) ((failed+=1)); echo "::error::PR #$pr $reason" ;;
        esac
        echo "- PR #$pr $reason" | tee -a "$GITHUB_STEP_SUMMARY"
    done <<< "$pulls"
    if (( !selected )); then echo "No open pull requests to refresh."; fi
    echo "Selected $selected, refreshed $refreshed, skipped $skipped, failed $failed" |
        tee -a "$GITHUB_STEP_SUMMARY"
    (( failed == 0 ))
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then main; fi
