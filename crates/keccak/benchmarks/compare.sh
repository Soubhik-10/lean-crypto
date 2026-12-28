#!/usr/bin/env bash
# Run the existing portable and assembly comparisons on the current Linux host.
set -euo pipefail
cd "$(dirname "$0")/../../.."
unset KECCAK_STACK_ONLY
git rev-parse HEAD
uname -srm
lscpu
rustc +1.97.1 -vV
printf 'RUSTFLAGS=%s\n' "${RUSTFLAGS:-<unset>}"
valgrind --version

# Both drivers print exactly one dispatch line, also in KECCAK_STACK_ONLY mode.
backend() {
    awk '/^Assembly implementation: / { assembly=$0 " | " }
         /^(existing SIMD: |leanSPHINCS batch backend: |SIMD batches unavailable$)/ {
             print assembly $0
             seen++
         }
         END { if (seen != 1) exit 1 }'
}

report_stack() {
    local native instrumented status=matched
    native=$(backend <<<"$1") || return 1
    instrumented=$(backend <<<"$2") || return 1
    if [[ $native != "$instrumented" ]]; then
        status="UNMATCHED dispatch, timing used $native"
    fi
    printf 'Massif process peak: %s bytes [%s] (%s)\n' "$3" "$instrumented" "$status"
}

measure() {
    local package=$1 bench=$2 features=$3 binary report timed traced peak
    printf '\n%s %s features=%s\n' "$package" "$bench" "${features:-default}"
    binary=$(cargo +1.97.1 bench --locked --no-run --message-format=json-render-diagnostics \
        -p "$package" --bench "$bench" --features "$features" |
        jq -ser --arg name "$bench" '[.[] | select(.target.name==$name and .executable) | .executable] | if length == 1 then .[0] else error("expected one benchmark") end')
    stat --printf='Executable bytes: %s\n' "$binary"
    size "$binary"
    timed=$("$binary")
    printf '%s\n' "$timed"

    # Run an untimed fixture pass under Massif. CPU dispatch can differ here.
    report=$(mktemp)
    echo "Instrumented backend and process stack"
    traced=$(KECCAK_STACK_ONLY=1 valgrind --quiet --tool=massif --heap=no --stacks=yes \
        --peak-inaccuracy=0 --massif-out-file="$report" "$binary")
    printf '%s\n' "$traced"
    peak=$(awk -F= '/^mem_stacks_B=/ { if ($2 > peak) peak=$2 }
        END { if (!peak) exit 1; print peak }' "$report")
    rm -f -- "$report"
    report_stack "$timed" "$traced" "$peak"
}

for asm in '' asm; do
    measure lean-keccak short_inputs "$asm"
    features=v160
    if [[ -n $asm ]]; then features+=,asm-keccak; fi
    measure lean-sphincs keccak_backend "$features"
    if [[ $(uname -m) == x86_64 ]]; then
        measure lean-sphincs keccak_backend "$features,fast-keccak"
    else
        echo 'fast-keccak x86 dispatch unavailable on this architecture'
    fi
done
