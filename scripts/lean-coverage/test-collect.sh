#!/usr/bin/env bash
set -euo pipefail
collector="$PWD/scripts/lean-coverage/collect.sh"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
mkdir -p formal/.cache/coverage
dir=formal/.cache/coverage
printf '%s\n' Dsa.test Ecdsa.test Facade.test LeanCrypto.test > "$dir/required.txt"
cat > "$dir/bindings.jsonl" <<'JSON'
["Dsa","ml-dsa/src/native/algorithm.rs","matrix","Dsa.test"]
["Ecdsa","ecdsa/src/api.rs","verify","Ecdsa.test"]
JSON
if bash "$collector" dsa 2>error; then
    echo 'A missing facade checker was silently accepted' >&2
    exit 1
fi
grep -q 'missing source bindings' error
echo '["Facade","crypto/src/ecdsa.rs","verify","Facade.test"]' >> "$dir/bindings.jsonl"
bash "$collector" dsa
jq -e '(.bindings | length) == 3 and (.required | index("LeanCrypto.test") != null)' "$dir/dsa.json"
