#!/usr/bin/env bash
# Usage: bash scripts/lean-coverage.sh BASE HEAD
set -euo pipefail
shopt -s inherit_errexit
export LC_ALL=C

head=$(git rev-parse --verify "$2^{commit}")
base=$(git merge-base "$1" "$head")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Keep paths as data. Neither checkout nor execute anything from the PR.
git diff --no-ext-diff --no-renames --name-only -z "$base" "$head" |
    jq -Rs 'split("\u0000")' > "$tmp/changes"

count() {
    jq -r --arg pattern "$1" 'map(select(test($pattern; "m"))) | length' "$tmp/changes"
}

# Mirror check_dsa.py and extract_sphincs.py, including shared and Cargo inputs.
snapshot() {
    local rev=$1 family=$2 manifest entry path key hash
    local -a paths=("crates/$family/src" "crates/$family/Cargo.toml")
    if [[ $family == sphincs ]]; then
        manifest=formal/V160/upstream.json
        paths+=(Cargo.toml Cargo.lock)
    else
        manifest="formal/Dsa/$family.json"
        paths+=(crates/keccak-lanes/src crates/keccak-lanes/Cargo.toml)
    fi

    git ls-tree -rz "$rev" -- "${paths[@]}" |
        while IFS= read -r -d '' entry; do
            path=${entry#*$'\t'}
            [[ $path != */src/* || $path == *.rs ]] || continue
            case "$path" in
                crates/keccak-lanes/*) key="../${path#crates/}" ;;
                crates/ml-dsa/*|crates/slh-dsa/*) key=${path#crates/*/} ;;
                *) key=$path ;;
            esac
            # Hash the blob itself, never a symlink target or a checkout filter.
            entry=${entry%%$'\t'*}
            hash=$(git cat-file blob "${entry##* }" | sed -z 's/\r\n/\n/g' | sha256sum)
            jq -cn --arg key "$key" --arg hash "${hash%% *}" '{($key): $hash}'
        done | jq -s 'add // {}' > "$tmp/actual"

    if ! git cat-file blob "$rev:$manifest" 2>/dev/null |
        jq -es --arg family "$family" '
            select(length == 1) | .[0] | if $family == "sphincs" then .rust.sources else . end
            | select(type == "object" and length > 0)
            | select(all(.[]; test("^[a-f0-9]{64}$")))' > "$tmp/pins" 2>/dev/null; then
        echo 'Missing or invalid manifest'
        return
    fi
    jq -r --slurpfile pins "$tmp/pins" '
        (keys | map(select(endswith(".rs")))) as $rs
        | [$rs[] as $k | select(.[$k] == $pins[0][$k]) | $k] as $matches
        | "\($matches | length)/\($rs | length)" +
          (if . == $pins[0] then "" else " **drift**" end)' "$tmp/actual"
}

row() {
    local family=$1 label=$2 before after sources models
    sources=$(count "^crates/$family/src/.*[.]rs$")
    models=$(count "$3")
    if (( sources && !models )); then
        review+=("$label")
    fi
    before=$(snapshot "$base" "$family")
    after=$(snapshot "$head" "$family")
    printf '| %s | %s | %s | %s | %s |\n' "$label" "$sources" "$models" "$before" "$after"
}

review=()
rust=$(count '^crates/[^/]+/src/.*[.]rs$')
lean=$(count '^formal/.*[.]lean$')
lanes=$(count '^crates/keccak-lanes/src/.*[.]rs$')
other=$((rust - lanes - $(count '^crates/(ml-dsa|slh-dsa|sphincs)/src/.*[.]rs$')))
cat <<EOF
<!-- lean-coverage-report -->
### Lean vs Rust coverage

This PR changes **$rust** Rust files (\`crates/*/src\`) and **$lean** Lean files (\`formal/\`) at \`${head:0:8}\`.

| Proof inputs | Rust changed | Lean changed | Rust pins at base | Rust pins at head |
| --- | ---: | ---: | ---: | ---: |
EOF
row ml-dsa ML-DSA '^formal/(Dsa/(Native/)?|Adapters/)Ml.*[.]lean$'
row slh-dsa SLH-DSA '^formal/Dsa/(Native/)?Slh.*[.]lean$'
row sphincs 'leanSPHINCS 160-v1' '^formal/(V160/.*|Adapters/V160)[.]lean$'
echo
for family in "${review[@]}"; do
    echo "- **$family** Rust changed without edits to its family-specific Lean files. Review the existing contracts."
done
if (( other > 0 )); then
    echo "- Changed Rust files outside the three snapshots — **$other**."
fi
if (( lanes > 0 )); then
    echo "- Changes to shared Keccak lanes affect both DSA snapshots."
fi
cat <<EOF

Pins show matching Rust files / total per snapshot. Both DSA snapshots include shared Keccak lanes. **Drift** also flags removed inputs and Cargo changes.

Matching hashes do not prove correctness. Nightly checks cover DSA wrapper models and selected Rust operations, plus the 160-v1 reference scheme and selected scalar AArch64 operations. This report runs no proofs.
EOF
