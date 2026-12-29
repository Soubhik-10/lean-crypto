# The published four-build run predates the assembly and SHA-2 switches.
def flags:
    if $count == 64 then [.native_sha2, .asm_keccak, .shared_shake, .fast_keccak]
    else [.native_sha2 // false, .asm_keccak // false, .shared_shake, .fast_keccak] end;
def build_name:
    [if .fast_keccak then "fast-keccak" else empty end,
     if .asm_keccak then "asm-keccak" else empty end,
     if .shared_shake then "shared-shake" else empty end,
     if .native_sha2 then "native-sha2" else empty end]
    | if length == 0 then "Default" else join(" + ") end;
def median: sort | (.[1] + .[2]) / 2;
def decimal: . * 100 | round / 100;
def duration:
    if . >= 1000000 then "\(. / 1000000 | decimal) ms"
    elif . >= 1000 then "\(. / 1000 | decimal) µs"
    else "\(decimal) ns" end;
def ratio: (if . < 1 then "🔴 " else "" end) + "\(decimal)×";
def comparison:
    if length != 4 or any(.[]; (.native_median_ns | type) != "number" or .native_median_ns <= 0
                             or (.reference_median_ns | type) != "number" or .reference_median_ns <= 0)
    then error("Missing or invalid comparison")
    else {native: (map(.native_median_ns) | median | duration),
          reference: (map(.reference_median_ns) | median | duration),
          speedup: (map(.reference_median_ns / .native_median_ns) | median | ratio)}
    end;

# The two-file and four-build reports show native times with the pass range.
def timing:
    if any(.[]; type != "number" or . <= 0) then error("Missing or invalid median")
    elif length == 1 then .[0] | duration
    else "\(median | duration) [\(min | duration)–\(max | duration)]" end;
def table($builds):
    "| Scheme | Build | Keygen | Sign | Verify |",
    "| --- | --- | ---: | ---: | ---: |",
    (("leanSPHINCS", "ML-DSA-44", "ML-DSA-65", "SLH-DSA-SHAKE-128s",
      "SLH-DSA-SHAKE-256s", "SLH-DSA-SHAKE-256f", "P-384", "P-521") as $scheme |
        $builds[] as $build |
        ["keygen", "sign", "verify"] | map(. as $op |
            [$build[].cases[$scheme + "/" + $op].native_median_ns] | timing) as $times |
        "| \($scheme) | \($build[0].name) | \($times | join(" | ")) |");
def native_report:
    # RustCrypto and AWS-LC share native keygen and verification samples.
    map(map({name: build_name, cases: INDEX(.summary[]; .case)})) as $runs |
    if length == 2 then table($runs) else
        "## Default and both features", "", "Median of pass medians [minimum–maximum].", "",
        table([$runs[0],$runs[3]]),
        "", "## Fast Keccak only and shared SHAKE only", "", table([$runs[1],$runs[2]])
    end;

def summarize_build:
    {build: (.[0] | build_name), batch: .[0].sphincs_batch, x4: .[0].keccak_x4,
     rows: ([.[].summary[]] | group_by([.case, .reference]) | map(
        {case: .[0].case, reference: .[0].reference, result: comparison}))};
def build_details:
    "", "<details><summary>\(.build)</summary>", "",
    "| Scheme | Reference | Keygen | Signing | Verification |",
    "| --- | --- | ---: | ---: | ---: |",
    (.rows | map(select(.case | test("/(keygen|sign|sign-randomized-into|verify)$"))) |
        group_by([(.case | split("/")[0]), .reference]) |
        if length != 10 then error("Missing scheme or reference") else .[] end |
        sort_by(.case) |
        if length != 3 then error("Incomplete signature operations") else . end |
        "| \(.[0].case | split("/")[0]) | \(.[0].reference) | \(map(.result | "\(.native) (\(.speedup))") | join(" | ")) |"),
    "", "32-byte digest verification and standalone hashes (Keccak ×4 backend \(.x4))", "",
    "| Workload | Reference | Native | Reference time | Speedup |",
    "| --- | --- | ---: | ---: | ---: |",
    (.rows[] | select(.case | test("(^Keccak|^SHAKE|/verify-tempo-32$)")) |
        "| \(.case) | \(.reference) | \(.result.native) | \(.result.reference) | \(.result.speedup) |"),
    "", "</details>";
def full_report:
    map(summarize_build) |
    "## leanSPHINCS across builds", "",
    "| Build | Batch backend | Keygen | Signing | Verification |",
    "| --- | --- | ---: | ---: | ---: |",
    (.[] | [.rows[] | select(.case | startswith("leanSPHINCS/")) | .result.native] as $times |
        if ($times | length) != 3 then error("Incomplete leanSPHINCS timings") else
            "| \(.build) | \(.batch) | \($times | join(" | ")) |" end),
    "", "## Signature and hash comparisons", "",
    "Each build shows native times and median reference/native ratios over four passes. 🔴 marks a faster reference. ML-DSA signing is randomized against AWS-LC and deterministic against RustCrypto.",
    (.[] | build_details);

# Read the original archived case names without changing the measurements.
map(.summary[].case |= sub("^leanSPHINCS-160-v1/"; "leanSPHINCS/")) |
if length != $count or (map([.revision, .arch, .rustc, .rustflags, .fixture_count, .rounds,
                             (.summary | map([.case, .reference]) | sort)]) | unique | length) != 1
    or any(group_by(.pass)[]; (map([.cpu, .order_seed]) | unique | length) != 1)
then error("Mismatched benchmark inputs") else . end |
if $count == 2 then
    if (.[0] | flags) != [false,false,false,false] or (.[1] | flags | any(. == true) | not) or .[0].pass != .[1].pass
    then error("Expected default and feature-enabled runs") else map([.]) | native_report end
else
    (if $count == 64 then [false,true] else [false] end) as $extra |
    group_by(flags) |
    if map(.[0] | flags) != [$extra[] as $sha | $extra[] as $asm |
            (false,true) as $shake | (false,true) as $fast | [$sha,$asm,$shake,$fast]]
       or any(.[]; (map(.pass) | sort) != [1,2,3,4] or
           (map([.binary_sha256, .sphincs_batch, .keccak_x4]) | unique | length) != 1)
    then error("Missing build, duplicate pass or changed binary/backend")
    elif $count == 64 then full_report
    else native_report end
end
