#!/usr/bin/env bash
# Called only after all proof and rejection checks in the job succeeded.
set -euo pipefail
cd formal/.cache/coverage
case "$1" in
    v160) groups='["V160"]' ;;
    dsa) groups='["Dsa","Ecdsa","Facade"]' ;;
    library) groups='["NativeSha2","KeccakStream","FastKeccak","SharedShake","Cleanup"]' ;;
    *) exit 2 ;;
esac

# A match against Rust alone cannot establish a proof. The Lean audit emits
# names after checking theorem kinds and the transitive axiom dependencies.
jq -en --arg job "$1" --argjson groups "$groups" --rawfile audit required.txt \
    --slurpfile bindings bindings.jsonl '
    ($audit | split("\n") | map(select(length > 0)) | unique) as $required |
    if any($groups[]; . as $g | all($required[]; startswith($g + ".") | not))
    then error("missing Lean audit for " + $job) else . end |
    # Each listed source checker emits bindings. Other namespaces can
    # contribute audited theorems without owning any Rust definitions.
    if any($groups[]; . as $g | all($bindings[]; .[0] != $g))
    then error("missing source bindings for " + $job) else . end |
    if any($bindings[]; . as [$group, $path, $name, $witness] |
        ($groups | index($group)) == null or
        ($witness | startswith($group + ".") | not) or
        ($required | index($witness)) == null)
    then error("binding without a required theorem in " + $job) else . end |
    {schema: 1, job: $job, sha: env.GITHUB_SHA, run: env.GITHUB_RUN_ID,
     attempt: env.GITHUB_RUN_ATTEMPT, required: $required, bindings: ($bindings | unique)}
' > "$1.json"
