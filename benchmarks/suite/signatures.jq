# Read the full signature matrix after dropping individual samples.
def flags: [.native_sha2, .asm_keccak, .shared_shake, .fast_keccak];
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

if length != 64 or (map([.revision, .arch, .rustc, .rustflags, .fixture_count, .rounds,
                         (.summary | map([.case, .reference]) | sort)]) | unique | length) != 1
    or any(group_by(.pass)[]; (map([.cpu, .order_seed]) | unique | length) != 1)
    or (map(flags) | unique) != [(false,true) as $sha | (false,true) as $asm |
        (false,true) as $shake | (false,true) as $fast | [$sha,$asm,$shake,$fast]]
then error("Expected all 16 builds and four matched passes") else . end |
group_by(flags) | map(
    if (map(.pass) | sort) != [1,2,3,4] or
       (map([.binary_sha256, .sphincs_batch, .keccak_x4]) | unique | length) != 1
    then error("Missing pass, duplicate pass or changed binary/backend") else . end |
    {build: (.[0] | build_name), batch: .[0].sphincs_batch, x4: .[0].keccak_x4,
     rows: ([.[].summary[]] | group_by([.case, .reference]) | map(
        {case: .[0].case, reference: .[0].reference, result: comparison}))}
) |
"## Signature and hash comparisons", "",
"Each cell shows the native time and the median reference/native ratio over four matched passes. 🔴 marks a faster reference. ML-DSA signing is randomized against AWS-LC and deterministic against RustCrypto.", "",
"### leanSPHINCS 160-v1 across builds", "",
"| Build | Batch backend | Keygen | Signing | Verification |",
"| --- | --- | ---: | ---: | ---: |",
(.[] | [.rows[] | select(.case | startswith("leanSPHINCS-160-v1/")) | .result.native] as $times |
    "| \(.build) | \(.batch) | \($times | join(" | ")) |"),
(.[] |
    "", "### \(.build)", "",
    "| Scheme | Reference | Keygen | Signing | Verification |",
    "| --- | --- | ---: | ---: | ---: |",
    (.rows | map(select(.case | test("/(keygen|sign|sign-randomized-into|verify)$"))) |
        group_by([(.case | split("/")[0]), .reference]) |
        if length != 10 then error("Missing scheme or reference") else .[] end |
        sort_by(.case) |
        if length != 3 then error("Incomplete signature operations") else . end |
        "| \(.[0].case | split("/")[0]) | \(.[0].reference) | \(map(.result | "\(.native) (\(.speedup))") | join(" | ")) |"),
    "", "<details><summary>32-byte digest verification and standalone hashes (Keccak ×4 backend \(.x4))</summary>", "",
    "| Workload | Reference | Native | Reference time | Speedup |",
    "| --- | --- | ---: | ---: | ---: |",
    (.rows[] | select(.case | test("(^Keccak|^SHAKE|/verify-tempo-32$)")) |
        "| \(.case) | \(.reference) | \(.result.native) | \(.result.reference) | \(.result.speedup) |"),
    "", "</details>")
