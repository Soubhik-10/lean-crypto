#!/usr/bin/env bash
# Compare two checkouts with the same compiler, flags, CPU and Divan arguments.
set -euo pipefail
cd "$(dirname "$0")"
base=${1:?pass the base benchmarks/crypto directory}
# A PR base from before the rename still has the original workspace layout.
if [[ $base == */crypto && ! -f $base/Cargo.toml && -f ${base%/crypto}/evm2/Cargo.toml ]]; then
    base=${base%/crypto}/evm2
fi
target=${BENCH_TARGET:-codspeed}
features=${FEATURES:-}
base_features=${BASE_FEATURES:-$features}
cross=0
if [[ $features != "$base_features" ]]; then cross=1; fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cpu=$(awk '/^Cpus_allowed_list:/ {split($2, list, /[-,]/); print list[1]}' /proc/self/status)

build() {
    local root=$1 flags=$2
    local args=(--locked --release --bench "$target" --message-format=json-render-diagnostics)
    if [[ -n $flags ]]; then args+=(--features "$flags"); fi
    # The codspeed target belongs to the root package in both layouts.
    if [[ $target != codspeed ]]; then args+=(-p "$BENCH_PACKAGE"); fi
    cargo build --manifest-path "$root/Cargo.toml" "${args[@]}" |
        jq -er 'select(.executable != null) | .executable'
}

# Keep a separate binary even when both feature sets use the same checkout.
cp "$(build "$base" "$base_features")" "$tmp/base"
cp "$(build . "$features")" "$tmp/head"

measure() {
    # Read the tree depth and median column from the pinned Divan output.
    taskset -c "$cpu" "$tmp/$1" --bench --color never --sample-count 9 --min-time 0.03 \
        --skip reference --skip RustCrypto --skip ecrecover --skip keccak256 |
    awk -v cross="$cross" '
        BEGIN { scale["ps"]=0.001; scale["ns"]=1; scale["µs"]=1000; scale["ms"]=1e6; scale["s"]=1e9 }
        /(├|╰)─/ {
            gsub(/│  /, "   ", $0)
            match($0, /(├|╰)─ /)
            depth=(RSTART-1)/3
            row=substr($0,RSTART+RLENGTH)
            gsub(/│/, " ", row)
            split(row, fields, " ")
            if (cross && !depth) fields[1]="sphincs"
            # Match older bases and show the scheme just once in the full path.
            if (depth == 1) {
                sub("^" path[0] "_", "", fields[1])
                if (fields[1] == "key_gen")
                    fields[1] = path[0] ~ /^ml_dsa_/ ? "keypair_from_seed" : "keypair_from_rng"
                if (fields[1] == "v160_key_gen")
                    fields[1] = "lean_sphincs_v160_public_key_from_seed"
            }
            path[depth]=(depth ? path[depth-1] "/" : "") fields[1]
            if (fields[2] == "") next
            if (fields[6] <= 0 || !(fields[7] in scale)) exit 1
            print path[depth], fields[6]*scale[fields[7]]
            count++
        }
        END { if (!count) exit 1 }
    '
}

# Reverse the order on the second pass to reduce warm-up and clock drift.
measure base > "$tmp/base1"
measure head > "$tmp/head1"
measure head > "$tmp/head2"
measure base > "$tmp/base2"

echo "### Same-runner comparison ($target)"
echo
echo "Base \`$(git -C "$base" rev-parse --short HEAD)\` and candidate \`$(git rev-parse --short HEAD)\`"
echo "$(awk -F ': ' '/^model name/ {print $2; exit}' /proc/cpuinfo), CPU $cpu, $(rustc --version)"
if [[ $features == *fast-keccak* ]]; then
    if grep -qw avx2 /proc/cpuinfo && grep -qw avx512f /proc/cpuinfo && grep -qw avx512vl /proc/cpuinfo; then
        echo "Native runner exposes AVX2, AVX-512F and AVX-512VL."
    else
        echo "Native runner lacks AVX-512 support required for wide dispatch. This measures the fallback."
    fi
fi
echo
feature_label() {
    case "$1" in
        ''|v160) printf default ;;
        *) printf '%s' "${1#v160,}" ;;
    esac
}
echo "Features: \`$(feature_label "$base_features")\` → \`$(feature_label "$features")\`. Flags: \`${RUSTFLAGS:-default}\`."
echo "Mean of two medians in ns per operation. Negative changes are faster."
echo
echo '| Case | Base | Head | Time change |'
echo '| --- | ---: | ---: | ---: |'
awk '
    FNR==1 { pass++ }
    {
        if (seen[pass,$1]++ || $2 <= 0) exit 1
        if (pass==1) names[++n]=$1
        if (pass<=2) base[$1]+=$2/2
        else head[$1]+=$2/2
    }
    END {
        for (i=1; i<=n; i++) {
            name=names[i]
            if (!(name in head)) continue
            if (!seen[2,name] || !seen[3,name] || !seen[4,name]) exit 1
            label=name
            sub(/\/(lean_sphincs_)?v160_/, "/leanSPHINCS/", label)
            printf "| %s | %.1f | %.1f | %+.2f%% |\n", label, base[name], head[name], 100*(head[name]/base[name]-1)
            compared++
        }
        if (!compared) exit 1
    }
' "$tmp/base1" "$tmp/base2" "$tmp/head1" "$tmp/head2"
