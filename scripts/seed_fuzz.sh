#!/bin/sh
# Seed the 144-bit signature fuzzers from the immutable reference fixtures.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
out="$root/fuzz/corpus"
full=false
while [ "$#" -gt 0 ]; do
    case "$1" in
        --out) out=$2; shift 2 ;;
        --full-signing-corpus) full=true; shift ;;
        *) echo "usage: $0 [--out DIR] [--full-signing-corpus]" >&2; exit 2 ;;
    esac
done
mkdir -p "$out/verify_wire" "$out/mutate_valid" "$out/sign_differential"
fixture="$root/crates/lean-sphincs/tests/vectors/known_answer.hex"
key=$(sed -n '1p' "$fixture")
signature=$(sed -n '2p' "$fixture")
message=$(awk 'BEGIN { for (i=0; i<36; i++) printf "%02x", (7*i+3)%256 }')
printf '%s%s%s' "$key" "$message" "$signature" | xxd -r -p > "$out/verify_wire/seed-valid"
printf '%s%s%s00' "$key" "$message" "$signature" | xxd -r -p > "$out/verify_wire/seed-extended"
for length in 0 17 18 5561 5562 7005 7006 8449 8450 9929; do
    { printf '%s%s' "$key" "$message"; printf '%s' "$signature" | cut -c "1-$((length*2+1))" | head -c "$((length*2))"; } |
        xxd -r -p > "$out/verify_wire/seed-truncated-$length"
done
index=0
while read -r name fields; do
    printf '%s' "$fields" | tr -d ' ' | xxd -r -p > "$out/verify_wire/seed-reject-$index"
    index=$((index+1))
done < "$root/crates/lean-sphincs/tests/vectors/known_answer_rejects.hex"
printf '\000' > "$out/mutate_valid/seed-valid"
seed=0b30557a9fc4e90e33587da2c7ec11365b80a5caef14395e83a8cdf2173c6186
printf '%s%s' "$seed" "$message" | xxd -r -p > "$out/sign_differential/seed-known"
printf '\000' > "$out/sign_differential/seed-short"
if [ "$full" = true ]; then
    for value in 0 1 127 128 170 255; do
        awk -v v="$value" 'BEGIN { for(i=0;i<32;i++) printf "%02x",v; for(i=0;i<36;i++) printf "%02x",255-v }' |
            xxd -r -p > "$out/sign_differential/seed-repeated-$value"
    done
fi
