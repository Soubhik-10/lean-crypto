# Single-pass setup for fresh SLH-DSA prepared keys

Refs #267. Keep the constructor experimental. Generating a fresh key and
its public cache together saved about half the setup time. Through the
first signature the median paired savings fell to 11.23% for SHAKE-128s,
5.07% for SHAKE-256s and 5.54% for SHAKE-256f. For four signatures the
median savings were 2.60%, 1.01% and 0.55%, with at least one slower pair
per profile. That gives a reason to revisit the API for workloads that
frequently replace prepared keys. Reusing an existing prepared key gains
nothing from the change. For single-use keys this experiment does not
compare against signing directly without a cache.

## Candidate and checks

The [patch](slh-single-pass.patch) applies to a scratch copy of
`crates/slh-dsa` at `e284a296d4c1b9208c607b23230f72225061959b`.
The ordinary constructor still uses `public_root` with no cache allocation.
The candidate checks the storage length, draws the same three seeds, then
uses the existing level-by-level cache traversal to supply the root.
Only public WOTS+ leaves and internal nodes below the root go into the
caller buffer. A private pairing of the owned signing key and immutable
borrow of the nodes lets the caller obtain the usual prepared view.
The key retains its existing zeroizing destructor. Checked imports still
recompute the root, and preparing an imported key checks the cached root
against the embedded one.

The extended `top_tree_cache` suite passed all four release tests. With
identical incremental entropy starting at byte 7 it compared all three RNG
requests, secret and public encodings, every cache byte, deterministic
and fixed-randomness signatures, and successful verification with empty
and 255-byte contexts. One-byte-short and one-byte-long buffers retained
their sentinel values with zero RNG requests. The mismatched-root checks
also passed. The prototype compiled for `thumbv7em-none-eabi` with default
and shared SHAKE. No board measurements were taken.

The shipped constructors, cache, proofs and source bindings are unchanged.
Existing key generation and cache proofs cover the shipped code only.
An API change would also need proof coverage for the new constructor,
including rejection before drawing randomness or writing cache bytes.

## Latency

The [observations](slh-single-pass.csv) are cumulative nanoseconds from
the start of setup through setup, signature one and signature four.
The table reports median [min..max] in milliseconds. The final column
divides each four-signature duration, including setup, by four.

| SHAKE | Path | Setup | Through first | Through four, per message |
| --- | --- | ---: | ---: | ---: |
| 128s | new + prepare | 117.52 [116.35..118.41] | 515.51 [510.29..524.63] | 429.07 [423.61..441.04] |
| 128s | Combined | 59.18 [58.34..62.30] | 459.84 [455.58..482.81] | 414.83 [410.77..432.44] |
| 256s | new + prepare | 111.43 [110.70..118.98] | 771.71 [761.30..794.11] | 689.75 [679.86..707.67] |
| 256s | Combined | 57.08 [55.39..59.65] | 738.04 [704.48..773.00] | 679.76 [665.50..735.75] |
| 256f | new + prepare | 6.82 [6.51..8.37] | 78.27 [76.20..85.16] | 72.43 [71.88..80.55] |
| 256f | Combined | 3.27 [3.19..3.97] | 73.89 [71.74..75.25] | 72.03 [69.74..78.36] |

Each path ran once for warmup and seven more times in alternating order.
Savings are the median of `1 − combined / separate` within each pair.
All 21 pairs favored the combined path at setup and through the first
signature. At four signatures it won 6, 5 and 5 of the seven pairs.

The [probe](slh-single-pass.rs) timed both paths in the same prototype
binary. The separate path calls `new` followed by `prepare`. Each run signs
four 64-byte messages filled with byte values 0 through 3 using deterministic
`sign_with_context_into` with context `bench`. RNG filling and view creation
are timed. Storage allocation, key destruction and comparisons are outside
the timers. Every pair reproduced all cache and signature bytes.

This was a shared Intel Core i5-1340P Windows x64 host with the probe
pinned to logical processor 2, default SSE2, Rust 1.97.1, opt-level 3 and
no cross-crate LTO. Other timed experiments ran separately. The process
used 72.55 CPU seconds over 76.12 elapsed seconds. Background activity and
frequency changes remain possible. Small differences in the four-message
averages should be treated cautiously.

## Storage and code size

Bytes in **new + prepare / combined** order. The caller supplies exactly
the same cache and output storage for either path.

| SHAKE | Public cache | One signature | Setup peak | Through first peak |
| --- | ---: | ---: | ---: | ---: |
| 128s | 16,352 | 7,856 | 4,368 / 3,488 | 5,376 / 5,376 |
| 256s | 16,320 | 29,792 | 4,800 / 3,712 | 5,824 / 5,840 |
| 256f | 960 | 49,856 | 4,800 / 3,712 | 5,824 / 5,840 |

The [stack marker](../evm2/dsa/SIGNING_STACK.md#observed-stack-peaks-on-the-host)
measured the deepest observed call using Rust nightly `f7575a9da` with
`-Zinstrument-mcount` on the library and its dependencies. It includes
the operation frame holding the key and excludes caller buffers.
Instrumentation affects frame layout and can miss runtime calls. These
observations do not bound production stack use.

Across all three parameter sets the linked Windows x64 `.text` sections
were 156,921 bytes for the separate path alone, 150,745 for combined alone
and 161,433 for both (+4,512 over separate). These are whole executables
using the same driver with compile-time path selection. The both-path
build also includes the runtime choice. Linking just the combined path
can discard the standalone root traversal.

## Reproduce

Use Python 3, Git, LLVM tools, Rust 1.97.1 with the Cortex-M target and
the nightly above. Start with a fresh `target/slh-setup` on Windows.
The [builder](slh-single-pass.py) uses locked Cargo dependencies, applies
the patch only under `target/`, runs agreement tests, builds the embedded
libraries, and prints stack peaks for zero and one signature.

```powershell
python benchmarks/experiments/slh-single-pass.py
$dir = Resolve-Path target/slh-setup
foreach ($variant in 'separate', 'combined', 'both') {
    llvm-size -A "$dir/$variant.exe" | Select-String -SimpleMatch '.text'
}
$runner = Get-Process -Id $PID
$original = $runner.ProcessorAffinity
try {
    $runner.ProcessorAffinity = [IntPtr]4
    $probe = Start-Process -WindowStyle Hidden -FilePath "$dir/timings.exe" -PassThru `
        -RedirectStandardOutput "$dir/results.csv" -RedirectStandardError "$dir/errors.txt"
    $probe.WaitForExit()
    if ($probe.ExitCode -ne 0) { throw "Probe failed, see $dir/errors.txt" }
} finally {
    $runner.ProcessorAffinity = $original
}
```
