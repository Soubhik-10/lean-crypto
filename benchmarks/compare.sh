#!/usr/bin/env bash
# Focused presets over the existing build/run/report suite.
set -Eeuo pipefail
HERE=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
ROOT=$(cd -- "$HERE/.." && pwd -P)

usage() {
    cat <<'HELP'
Usage: bash benchmarks/compare.sh [native|backends|sphincs|sphincs-full|hashes|verifier] [plan|build|run|report] [options]
       bash benchmarks/compare.sh signatures [check|run] [--features shared-shake,fast-keccak,asm-keccak,native-sha2] [--cpu N]
       bash benchmarks/compare.sh signatures matrix [--all] --session PATH [--cpu N|N,N|N,N,N,N]
       bash benchmarks/compare.sh signatures report PATH
       bash benchmarks/compare.sh signatures report DEFAULT.json SECOND.json
Default: native run (builds, measures, then reports).
  signatures  All eight signatures, Keccak and SHAKE vs references. Defaults to check only.
  native    Native signing APIs, reference implementation and ecrecover
  backends  Also compare RustCrypto/assembly hashing and evm2 k256 recovery
  sphincs   leanSPHINCS comparison on SSE2/AVX2, portable/assembly
  sphincs-full  Also cover direct APIs, individual fixtures and hash kernels
  hashes    Isolated Alloy/upstream hash kernels across input sizes
  verifier  Aggregate proof verification against the pinned reference
  --session PATH      Output directory; required for report or --resume
  --cpu N             Pin to an allowed logical CPU (default: first allowed)
  --cc PROGRAM        C compiler executable (default: CC or cc)
  --samples N         Samples per process (default: 44; hashes: 30)
  --passes N          Fresh processes per configuration (default: 3)
  --sample-ms N       Adaptive batch target (default: 20 ms)
  --cooldown-seconds N  Delay between processes
  --timeout SECONDS   Per-binary timeout; 0 means no limit
  --bootstrap N       Report resamples (default: 2000)
  --resume            Resume validated tasks without rebuilding
Requires Linux and the tools listed in benchmarks/README.md.
HELP
}

[[ ${1-} != --help && ${1-} != -h ]] || { usage; exit 0; }
preset=native; action=run
if (($#)) && [[ $1 != --* ]]; then preset=$1; shift; fi
if [[ $preset == signatures ]]; then action=check; fi
if (($#)) && [[ $1 != --* ]]; then action=$1; shift; fi
if [[ $preset == signatures ]]; then
    if [[ $action == report ]]; then
        if [[ $# == 1 && -d $1 ]]; then
            files=("$1"/pass-*.json)
            if (( ${#files[@]} != 16 )); then
                # Drop individual samples before slurping the 64 pass reports.
                jq -c 'del(.measurements)' "${files[@]}" | jq -ersf "$HERE/suite/signatures.jq"
                exit
            fi
            set -- "$1"/pass-{1..4}-{default,fast-keccak,shared-shake,both}.json
        fi
        [[ $# == 2 || $# == 16 ]] || { usage >&2; exit 2; }
        for file in "$@"; do
            if [[ $file == *.gz ]]; then gzip -dc -- "$file"; else cat -- "$file"; fi
            printf '\n'
        done | jq -rs --argjson count "$#" '
            def backend($scheme):
                if $scheme == "P-384" or $scheme == "P-521" then
                    (if $scheme == "P-384" then "SHA-384" else "SHA-512" end) +
                    (if .native_sha2 then ", in-house" elif .asm_keccak then ", ASM build"
                     elif .fast_keccak and .shared_shake then ", second build"
                     elif .fast_keccak then ", Keccak build" elif .shared_shake then ", SHAKE build"
                     else ", default build" end)
                elif $scheme == "leanSPHINCS-160-v1" and .asm_keccak then
                    ["ASM", (if .fast_keccak then "fast Keccak" else empty end),
                     (if .shared_shake then "SHAKE" else empty end)] | join(" + ")
                elif $scheme == "leanSPHINCS-160-v1" and .fast_keccak then
                    if .shared_shake then "in-house fast Keccak + SHAKE" else "in-house fast Keccak" end
                elif .shared_shake then "in-house SHAKE"
                elif .fast_keccak then "default hashes, Keccak build"
                else "default" end;
            def duration:
                if type != "number" or . <= 0 then error("Missing or invalid median")
                elif . >= 1000000 then "\(. / 10000 | round / 100) ms"
                else "\(. / 10 | round / 100) µs" end;
            def timing:
                sort | length as $n |
                ((.[$n / 2 | floor] + .[($n - 1) / 2 | floor]) / 2 | duration) +
                (if $n > 1 then " [\(first | duration)–\(last | duration)]" else "" end);
            if length != $count or .[0].shared_shake != false or .[0].fast_keccak != false
                or (.[0].asm_keccak or .[0].native_sha2)
                or ($count == 16 and any(.[]; .asm_keccak or .native_sha2))
                or (.[1].shared_shake != true and .[1].fast_keccak != true and .[1].asm_keccak != true and .[1].native_sha2 != true)
            then error("Expected complete default and feature-enabled runs") else . end |
            if (map([.revision, .arch, .rustc, .rustflags, .fixture_count, .rounds]) | unique | length) != 1
                or any(group_by(.pass)[]; (map([.cpu, .order_seed]) | unique | length) != 1)
                or (.[0].pass != .[1].pass)
                or ($count == 16 and map([.pass, .fast_keccak, .shared_shake]) !=
                    [range(1;5) as $pass | (false,true) as $shake | (false,true) as $keccak | [$pass,$keccak,$shake]])
            then error("Mismatched benchmark inputs or builds") else . end |
            # RustCrypto and AWS-LC share the same native keygen and verify samples.
            (if $count == 16 then 4 else 2 end) as $width |
            [range($width) as $i | [range($i; length; $width) as $j | .[$j]] |
                if (map([.shared_shake, .fast_keccak, .binary_sha256]) | unique | length) != 1
                then error("Build changed between passes") else . end |
                map({shared_shake, fast_keccak, asm_keccak, native_sha2, cases: INDEX(.summary[]; .case)})] as $runs |
            ["leanSPHINCS-160-v1", "ML-DSA-44", "ML-DSA-65", "SLH-DSA-SHAKE-128s",
             "SLH-DSA-SHAKE-256s", "SLH-DSA-SHAKE-256f", "P-384", "P-521"] as $schemes |
            def table($builds):
                "| Scheme | Hash configuration | Keygen | Sign | Verify |",
                "| --- | --- | ---: | ---: | ---: |",
                ($schemes[] as $scheme | $builds[] as $build |
                    ["keygen", "sign", "verify"] | map(. as $op |
                        [$build[].cases[$scheme + "/" + $op].native_median_ns] | timing) as $times |
                    "| \($scheme) | \($build[0] | backend($scheme)) | \($times | join(" | ")) |");
            if $width == 2 then table($runs) else
                "## Default and both features", "",
                "Median of pass medians [minimum–maximum].", "", table([$runs[0],$runs[3]]),
                "", "## Fast Keccak only and shared SHAKE only", "", table([$runs[1],$runs[2]])
            end
        '
        exit
    fi
    # shellcheck source=suite/common.sh
    source "$HERE/suite/common.sh"
    case "$action" in check|run|matrix) ;; *) usage >&2; exit 2;; esac
    features=()
    full=false
    session=
    cpu=$(allowed_cpu_ids | sed -n '1p')
    while (($#)); do
        case "$1" in
            --all) [[ $action == matrix ]] || fail '--all requires matrix'; full=true; shift; continue;;
            --features) features=(--features "${2:?missing features}");;
            --session) session=${2:?missing session path};;
            --cpu) cpu=${2:?missing cpu};;
            --help|-h) usage; exit 0;;
            *) fail "Unknown signature option: $1";;
        esac
        shift 2
    done
    if [[ $action == matrix && $cpu == *,* ]]; then
        [[ $cpu =~ ^[0-9]+,[0-9]+(,[0-9]+,[0-9]+)?$ ]] || fail 'Provide one, two or four CPUs'
        IFS=, read -ra pass_cpus <<<"$cpu"
        [[ $(printf '%s\n' "${pass_cpus[@]}" | sort -u | wc -l) == "${#pass_cpus[@]}" ]] || fail 'Pass CPUs must be distinct'
    else
        check_cpu "$cpu"
        pass_cpus=("$cpu")
    fi
    toolchain=$(jq -r .toolchain "$HERE/suite/config.json")
    signature_binary() {
        cargo "+$toolchain" build --locked --profile bench --manifest-path "$HERE/crypto/signatures/Cargo.toml" \
            "$@" --message-format=json-render-diagnostics |
            jq -ser '[.[] | select(.target.name=="signatures" and .executable!=null) | .executable] |
                if length==1 then .[0] else error("Expected one signatures executable") end'
    }
    if [[ $action == check ]]; then
        binary=$(signature_binary "${features[@]}")
        exec taskset -c "$cpu" "$binary" --check
    fi
    lock_cpus "$cpu"
    BENCH_RUSTC=$(rustc "+$toolchain" -V)
    BENCH_REVISION=${BENCH_REVISION:-$(git -C "$ROOT" rev-parse HEAD 2>/dev/null || echo unknown)}
    export BENCH_CPU="$cpu" BENCH_RUSTC BENCH_REVISION
    if [[ $action == run ]]; then
        binary=$(signature_binary "${features[@]}")
        BENCH_BINARY_SHA256=$(digest "$binary")
        export BENCH_BINARY_SHA256
        exec taskset -c "$cpu" "$binary" --run
    fi
    [[ -n $session ]] || fail 'matrix requires a new --session directory'
    (( ${#features[@]} == 0 )) || fail 'matrix selects its own feature combinations'
    mkdir -p -- "$(dirname -- "$session")"
    mkdir -- "$session"
    # Cargo reuses the executable path. Freeze each binary before the next build.
    combinations=("")
    switches=(fast-keccak shared-shake)
    if $full; then switches+=(asm-keccak native-sha2); fi
    for switch in "${switches[@]}"; do
        for flags in "${combinations[@]}"; do combinations+=("${flags:+$flags,}$switch"); done
    done
    builds=()
    for flags in "${combinations[@]}"; do
        build=${flags//,/+}
        build=${build:-default}
        if ! $full && [[ $build == fast-keccak+shared-shake ]]; then build=both; fi
        builds+=("$build")
        features=()
        if [[ -n $flags ]]; then features=(--features "$flags"); fi
        binary=$(signature_binary "${features[@]}")
        cp -- "$binary" "$session/$build"
    done
    # Rotate both the groups of four and the positions within each group.
    # In the full matrix every build visits every quarter and each slot once.
    signature_pass() {
        local pass=$1 cpu=$2 build binary i group slot
        local -a order=(0 1 3 2)
        export BENCH_CPU="$cpu"
        for ((i=0; i<${#builds[@]}; i++)); do
            group=$(( (order[i/4] + pass - 1) % (${#builds[@]} / 4) ))
            slot=$(( (order[i%4] + pass - 1) % 4 ))
            build=${builds[group*4+slot]}
            printf 'Pass %s, CPU %s, build %s\n' "$pass" "$cpu" "$build" >&2
            binary="$session/$build"
            BENCH_BINARY_SHA256=$(digest "$binary")
            BENCH_SIGNATURE_PASS="$pass" BENCH_BINARY_SHA256="$BENCH_BINARY_SHA256" \
                taskset -c "$cpu" "$binary" --run >"$session/pass-$pass-$build.json" 2>>"$session/pass-$pass.log"
        done
    }
    pids=()
    for index in "${!pass_cpus[@]}"; do
        (
            for ((pass=index+1; pass<=4; pass+=${#pass_cpus[@]})); do
                signature_pass "$pass" "${pass_cpus[index]}"
            done
        ) &
        pids+=("$!")
    done
    failed=0
    for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
    (( failed == 0 )) || fail "Matrix failed. Check $session/pass-*.log"
    exec bash "$HERE/compare.sh" signatures report "$session"
fi
if [[ $preset == verifier ]]; then exec bash "$HERE/verifier.sh" "$action" "$@"; fi
case "$preset" in
    native) options=(--profile raw --targets native --hashing assembly --recovery libsecp256k1 --groups direct,ecrecover --samples 44 --passes 3 --sample-ms 20);;
    backends) options=(--profile raw --targets native --hashing portable,assembly --recovery libsecp256k1,k256 --groups direct,ecrecover --samples 44 --passes 3 --sample-ms 20);;
    sphincs) options=(--profile comparison --targets baseline,v3 --hashing portable,assembly --recovery libsecp256k1 --groups macro,reject --samples 44 --passes 3 --sample-ms 20);;
    sphincs-full) options=(--profile comparison --targets baseline,v3 --hashing portable,assembly --recovery libsecp256k1 --groups direct,macro,reject,hash --per-fixture --samples 44 --passes 3 --sample-ms 20);;
    hashes) options=(--profile hashes --targets native --hashing portable,assembly --recovery libsecp256k1 --groups hash --samples 30 --passes 3 --sample-ms 20);;
    *) printf 'error: unknown preset: %s\n' "$preset" >&2; usage >&2; exit 2;;
esac
case "$action" in plan|build|run|report) ;; *) printf 'error: unknown action: %s\n' "$action" >&2; exit 2;; esac
session=; resume=false; compiler=${CC:-cc}; bootstrap=2000
while (($#)); do
    case "$1" in
        --session|--cc|--bootstrap|--cpu|--samples|--passes|--sample-ms|--cooldown-seconds|--timeout)
            (($#>=2)) || { printf 'error: missing value for %s\n' "$1" >&2; exit 2; }
            case "$1" in
                --session) session=$2;; --cc) compiler=$2;; --bootstrap) bootstrap=$2;;
                *) options+=("$1" "$2");;
            esac
            shift 2;;
        --resume) resume=true; shift;;
        --help|-h) usage; exit 0;;
        *) printf 'error: unknown option: %s\n' "$1" >&2; exit 2;;
    esac
done
if [[ $resume == true && ( $action != run || -z $session ) ]]; then
    printf 'error: --resume requires run and an explicit --session\n' >&2; exit 2
fi
if ! [[ $bootstrap =~ ^(0|[1-9][0-9]{0,8})$ ]] || ((bootstrap<100 || bootstrap>100000)); then
    printf 'error: --bootstrap must be between 100 and 100000\n' >&2; exit 2
fi
cd -- "$ROOT"
if [[ $action == report ]]; then
    [[ -n $session ]] || { printf 'error: report requires --session\n' >&2; exit 2; }
    exec bash "$HERE/run.sh" report --session "$session" --bootstrap "$bootstrap"
fi
export CC=$compiler
compiler_id=${compiler##*/}; compiler_id=${compiler_id//[^a-zA-Z0-9_.-]/_}
export BENCH_BUILD=${BENCH_BUILD:-$ROOT/benchmarks/build/linux/compare-$preset-$compiler_id}
if [[ $action == plan ]]; then exec bash "$HERE/run.sh" plan "${options[@]}"; fi
if [[ $resume != true ]]; then
    command -v -- "$CC" >/dev/null || { printf 'error: C compiler not found: %s\n' "$CC" >&2; exit 2; }
    compiler_version=$("$CC" --version)
    printf 'C compiler: %s\n' "${compiler_version%%$'\n'*}" >&2
    bash "$HERE/run.sh" build "${options[@]}"
fi
[[ $action != build ]] || exit 0
session=${session:-benchmarks/results/compare-$preset-$(date -u +%Y%m%dT%H%M%SZ)}
run_options=(--session "$session"); [[ $resume != true ]] || run_options+=(--resume)
bash "$HERE/run.sh" run "${options[@]}" "${run_options[@]}"
bash "$HERE/run.sh" report --session "$session" --bootstrap "$bootstrap"
printf 'Results: %s/README-benchmarks.md\n' "$session"
