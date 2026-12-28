#!/usr/bin/env bash
# All state is local to this fixture. Neither GitHub nor PR code is invoked.
set -eu
source "$(dirname "$0")/publish.sh"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
GITHUB_REPOSITORY=example/repo
GITHUB_EVENT_NAME=workflow_run
PROOF_RUN=20 PROOF_ATTEMPT=1 PROOF_STATUS=available
EVENT_HEAD=$(printf 'a%.0s' {1..40})
EVENT_BASE=$(printf 'b%.0s' {1..40})
new_head=$(printf 'c%.0s' {1..40})
new_base=$(printf 'd%.0s' {1..40})
sleep() { :; }
rustup() { :; }
latest() { echo "${newer:-20:1}"; }
git() {
    case "$*" in
        'rev-parse HEAD') echo main ;;
        'rev-parse FETCH_HEAD') cut -d' ' -f2 "$RUNNER_TEMP/state" ;;
        fetch*) [[ $scenario != fetch ]] ;;
        cat-file*) return 0 ;;
        *) echo "Unexpected git command $*" >&2; return 1 ;;
    esac
}
render() {
    case "$scenario:$1:$2" in
        rapid:*:"$EVENT_HEAD") echo "$1 $new_head open" > "$RUNNER_TEMP/state" ;;
        rapid:"$EVENT_BASE":*) echo "$new_base $2 open" > "$RUNNER_TEMP/state" ;;
        closed:*) echo "$1 $2 closed" > "$RUNNER_TEMP/state" ;;
        broken:*) printf '<!-- lean-coverage-report -->\nCannot compare sources\n'; return 1 ;;
    esac
    printf '<!-- lean-coverage-report -->\n%s %s %s\n' "$1" "$2" "${3:-ok}"
}

github() {
    local endpoint=${2:-$1} base head state file id
    if [[ $1 == --silent ]]; then
        echo "$3 $4" >> "$RUNNER_TEMP/writes"
        case $3 in
            POST)
                cp "${6#body=@}" "$RUNNER_TEMP/$pr-100"
                if [[ $scenario == duplicate ]]; then cp "${6#body=@}" "$RUNNER_TEMP/$pr-101"; fi
                [[ $scenario != timeout ]] ;;
            PATCH)
                [[ $4 == */comments/100 ]] || return 1
                if [[ $scenario == deleted ]]; then rm "$RUNNER_TEMP/$pr-100"; return 1; fi
                cp "${6#body=@}" "$RUNNER_TEMP/$pr-100" ;;
            DELETE)
                [[ $4 == */comments/101 ]] || return 1
                rm "$RUNNER_TEMP/$pr-101" ;;
            *) return 1 ;;
        esac
        return
    fi
    case "$endpoint" in
        */pulls\?*) printf '[{"number":1}]\n[{"number":2}]\n' ;;
        */pulls/*)
            read -r base head state < "$RUNNER_TEMP/state"
            printf '{"number":%s,"state":"%s","draft":true,"mergeable":false,"head":{"repo":{"fork":true},"sha":"%s"},"base":{"sha":"%s","ref":"main"}}\n' \
                "$pr" "$state" "$head" "$base" ;;
        */comments\?*)
            if [[ $scenario == sweep && $pr == 1 ]]; then return 1; fi
            echo '[{"id":7,"user":{"login":"reviewer","type":"User"},"body":"<!-- lean-coverage-report -->"}]'
            for id in 101 100; do
                file="$RUNNER_TEMP/$pr-$id"
                if [[ -f $file ]]; then
                    jq -n --rawfile body "$file" --argjson id "$id" \
                        '[{id:$id,user:{login:"github-actions[bot]",type:"Bot"},body:$body}]'
                fi
            done ;;
        *) return 1 ;;
    esac
}

fixture() {
    scenario=$1
    RUNNER_TEMP=$tmp/$scenario
    mkdir "$RUNNER_TEMP"
    GITHUB_STEP_SUMMARY=$RUNNER_TEMP/summary
    echo "$EVENT_BASE $EVENT_HEAD open" > "$RUNNER_TEMP/state"
    : > "$RUNNER_TEMP/writes"
    NUMBER=1 newer=
}
check() {
    local status=0
    main > "$RUNNER_TEMP/log" || status=$?
    if [[ $status != "$1" ]] || ! grep -Fq "$2" "$RUNNER_TEMP/log"; then
        cat "$RUNNER_TEMP/log"
        echo "Unexpected result for $scenario" >&2
        exit 1
    fi
}

fixture rapid
check 0 "refreshed 1"
grep -Fq "$new_base $new_head ok" "$RUNNER_TEMP/1-100"
check 0 "already current"
grep -q 'event superseded' "$RUNNER_TEMP/log"
[[ $(wc -l < "$RUNNER_TEMP/writes") == 1 ]]

fixture duplicate
check 0 "refreshed 1"
[[ -f $RUNNER_TEMP/1-100 && ! -e $RUNNER_TEMP/1-101 ]]
grep -q '^DELETE .*/101$' "$RUNNER_TEMP/writes"
fixture timeout
check 0 "refreshed 1"
[[ $(wc -l < "$RUNNER_TEMP/writes") == 1 ]]
fixture deleted
echo '<!-- lean-coverage-report -->' > "$RUNNER_TEMP/1-100"
check 0 "refreshed 1"
grep -q '^POST ' "$RUNNER_TEMP/writes"
fixture closed
check 0 "closed"
[[ ! -s $RUNNER_TEMP/writes ]]
fixture stale
newer=21:1
check 0 "superseded by a different scheduled run"
[[ ! -s $RUNNER_TEMP/writes ]]
fixture rerun
check 0 "refreshed 1"
newer=20:2 PROOF_ATTEMPT=2
check 0 "refreshed 1"
grep -q '^PATCH .*/100$' "$RUNNER_TEMP/writes"
PROOF_ATTEMPT=1

fixture fetch
check 1 "reported fetch-error"
grep -q 'fetch-error' "$RUNNER_TEMP/1-100"
fixture broken
check 1 "reported inventory-error"
grep -q 'Cannot compare sources' "$RUNNER_TEMP/1-100"
scenario=fixed
check 0 "refreshed 1"
grep -q ' ok$' "$RUNNER_TEMP/1-100"
fixture sweep
NUMBER=
EVENT_HEAD=$new_head
check 1 "Selected 2, refreshed 1, skipped 0, failed 1"
if grep -q 'event superseded' "$RUNNER_TEMP/log"; then exit 1; fi
[[ -f $RUNNER_TEMP/2-100 && ! -e $RUNNER_TEMP/1-100 ]]
echo "Coverage publisher fixtures passed."
