# Splitting scalar SHAKE streams

Keep the existing scalar loops. Splitting both loops reduced the median
time for forty consecutive 20-byte reads by 8.9% on SHAKE128 and 8.3% on
SHAKE256. These medians were lower in all four rounds. In the 4,096-byte
SHAKE256 case the combined variant was 0.5% slower. It also added 3,616
bytes of code to the primitive executable and 16 bytes to its observed
stack peak.

The read-only change is worth distinguishing. ML-DSA-44 signing medians
were 1.4–3.8% lower, but the ranges overlapped for all three messages.
Only the message with byte 17 improved in all four rounds. Even the unchanged
reference SHAKE256 implementation varied by 4.1% on the 20-byte schedule
between the baseline and read-only runs. These results do not establish a
repeatable signing gain large enough to justify the extra loops.

## Timings

Times are nanoseconds per complete call. Each entry is the median of
four round medians. [The CSV](split.csv) preserves the round medians,
the minimum and maximum sample means over all rounds and the paired,
unchanged `shake` 0.1.0 timings. A lower time is better.

| Operation | Input / output bytes | Read chunk | Baseline | Update only | Read only | Both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE128 | 32 / 64 | 113 | 381 | 363 | 362 | 369 |
| SHAKE128 | 167 / 169 | 113 | 789.5 | 745.5 | 756.5 | 742 |
| SHAKE128 | 168 / 336 | 113 | 1,140 | 1,125 | 1,100.5 | 1,076 |
| SHAKE128 | 169 / 167 | 113 | 758 | 732 | 743 | 720.5 |
| SHAKE128 | 74 / 800 | 20 | 2,065.5 | 1,991 | 1,960 | 1,881.5 |
| SHAKE128 | 4096 / 4096 | 113 | 18,782 | 18,763.5 | 18,406.5 | 18,099 |
| SHAKE256 | 32 / 64 | 113 | 375 | 371 | 367 | 372 |
| SHAKE256 | 135 / 137 | 113 | 771 | 740.5 | 736 | 731 |
| SHAKE256 | 136 / 272 | 113 | 1,126 | 1,109.5 | 1,092 | 1,064 |
| SHAKE256 | 137 / 135 | 113 | 753.5 | 744.5 | 738.5 | 724 |
| SHAKE256 | 74 / 800 | 20 | 2,432 | 2,340 | 2,239.5 | 2,229.5 |
| SHAKE256 | 4096 / 4096 | 113 | 22,658 | 22,818.5 | 21,957.5 | 22,769 |
| ML-DSA-44 / 1 | 32 / 2420 | — | 188,480.5 | 188,662 | 183,807.5 | 188,596 |
| ML-DSA-44 / 9 | 32 / 2420 | — | 55,016.5 | 56,462 | 54,229 | 53,998 |
| ML-DSA-44 / 17 | 32 / 2420 | — | 878,054.5 | 893,215 | 844,784 | 849,777.5 |

Each stream starts with a new absorber. Input chunks are 97 bytes, so
the second update starts one byte into a word. Reads use 113 or 20 bytes
at a time, with a short last chunk where necessary. The corrected benchmark
checks both exact split schedules against the independent one-shot output
before timing. The seven paired samples within each round alternate order.
Each sample averages 10,000 calls for inputs shorter than 136 bytes or
1,000 otherwise. Storage is reused and only the written slice is consumed.

The last three rows sign into a reusable buffer with a cached ML-DSA-44
key from 32 bytes of value 7 and an empty context. The row suffix is the
decimal byte repeated 32 times in the message. Each sample averages 32
deterministic signatures. The driver compares the output with the same
operation using the default independent SHAKE reader outside the timer.
The zero chunk fields for these CSV rows mean the signing code chooses its
own schedule. With `shared-shake`, [mask and challenge sampling](../../ml-dsa/src/native/polynomial.rs)
use the scalar SHAKE256 reader. Matrix expansion still uses the SSE2 path
on this host. Key setup and generation of the expected signature are excluded.

## Executable size and stack

All counts are bytes. File size and the PE `.text` virtual size include
the timing harness, standard library and reference code. The primitive
and signing executables are separate. The CSV leaves the independent
reader's stack blank because the probes cover only the shared reader.

| Variant | SHAKE file | SHAKE code | SHAKE peak | ML file | ML code | ML peak |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| baseline | 160,768 | 115,670 | 1,696 | 274,432 | 220,470 | 19,712 |
| update | 162,816 | 117,398 | 1,696 | 275,968 | 222,198 | 19,664 |
| read | 162,816 | 117,558 | 1,712 | 275,456 | 221,446 | 19,728 |
| both | 164,352 | 119,286 | 1,712 | 276,992 | 223,174 | 19,680 |

The separate stack build uses the [signing probe's marker](../../../benchmarks/evm2/dsa/signing_stack.rs)
immediately before each complete stream or signing call. `-Zinstrument-mcount`
instruments the concrete call wrapper and dependencies, with the hook and
outer driver uninstrumented. The lowest observed marker includes nested
permutation frames. Caller-owned input, destination and key storage are
excluded. Within each variant all tested stream sizes had the same observed
peak, as did all three signing messages. Instrumentation can alter frames
and miss uninstrumented callees. These observations are specific to the
instrumented build and provide no production stack bound.

## Reproduction

The [runner](split_streams.py) changes only temporary copies in
`target/shake270`. For each rate-bounded slice, it processes at most seven
bytes to reach a word boundary, all complete little-endian words and then
the residual bytes. The permutation boundary, zero-length handling,
deferred first permutation, padding, clones, zeroization and drop paths
remain identical. All four builds passed [the published and differential
stream tests](../tests/shake.rs), including empty calls, seeded and reader
clones, repeated reads and unaligned splits spanning multiple blocks.

Source revision `e284a296d4c1b9208c607b23230f72225061959b` with the corrected
SHAKE benchmark from `ce77ef8f3e539bdbaec193de01ac51d59534a7b4`. Use that
revision or another revision containing the same benchmark blob
`5667e0cd348c7409b0ce1d98cf63b4e5c40c242e`. From the workspace root on
Windows x64, select the compiler versions below and run

```powershell
python crates/shake/benchmarks/split_streams.py build ce77ef8f3e539bdbaec193de01ac51d59534a7b4
python crates/shake/benchmarks/split_streams.py run 2
```

The second command writes `target/shake270/split.csv`. The digit selects
the logical processor for the benchmark process and its children. The
recorded run used CPU 2 on an Intel Core i5-1340P with Windows 11 build
26300. Programs ran sequentially in the orders 0132, 1203, 2310 and 3021,
where 0–3 correspond to the four variant rows above. Other host activity,
including a separate test job, could affect elapsed times.

Cargo 1.97.1 built locked release dependencies for
`x86_64-pc-windows-msvc`. Direct builds used Rust 2024, opt-level 3,
one codegen unit, `-Ctarget-feature=+sse2` and no cross-crate LTO.
Timing and size used rustc 1.97.1 (`8bab26f4f`), and the separate
instrumented probes used rustc 1.100.0-nightly (`f7575a9da`).
These results apply to this scalar path and build. Other architectures,
SIMD kernels that bypass the reader, and alternate LTO settings were
not measured.
