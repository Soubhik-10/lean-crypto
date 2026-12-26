# Polynomial encoding measurements

Refs #119. Measurements use Rust 1.97.1 (8bab26f4f, LLVM 22.1.6),
an AMD Ryzen 9 8940HX, x86-64 with the default SSE2 backend, and the default
release profile (`opt-level=3`, no LTO, no `target-cpu` override).
All variants inherit `RUSTFLAGS='-C link-arg=/INCREMENTAL:NO'`;
`CARGO_ENCODED_RUSTFLAGS` is unset.

The baseline is `7d9b80581a46d3d6410dc742fe3beae623de4022`, grouped codecs are
`c6b1d56`, and the rejected grouped-plus-streamed-hints experiment is `b30c37a`.
The optimized baseline retains the byte-iterator and pending-bit loop in public
key import. Fixed groups remove those loops for 10-bit t1, 18/20-bit z and
6/4-bit w1. Each group occupies complete bytes and uses explicit little-endian
conversion, including the 72-bit group of four 18-bit coefficients.

## Whole operations

Build `cargo +1.97.1 build -p lean-ml-dsa --release --example encoding_bench`.
The example uses seed `[7; 32]`, a 32-byte message and an eight-byte context.
Each operation has eleven timed batches: 500 imports, 100 deterministic
signatures or 1,000 prepared verifications per batch. Key generation, preparation
and initial signing occur before the timed batches. Import includes key decoding,
matrix expansion and key hashing. Signing reuses the expanded signing key.

The final runs pin each process to affinity mask `65536` (logical processor 16)
with `AboveNormal` process priority. They run streamed/grouped/baseline, then
baseline/grouped/streamed. All batch maxima are within 5% of their minima.
Earlier exploratory unpinned and logical-processor-0 runs, and the first warmup
round on processor 16, had substantial drift and are excluded from the comparison.
These are local repeated measurements, not confidence intervals or cross-platform
performance guarantees. The signing workload has a fixed rejection pattern.

[Raw batch minima, medians and maxima](ml-encoding-119.csv) are in nanoseconds.
The following table averages the median from each final round, in microseconds.

| Parameter | Operation | Baseline | Grouped | Change |
| --- | --- | ---: | ---: | ---: |
| 44 | Import | 47.722 | 44.488 | -6.8% |
| 44 | Sign | 1,135.684 | 1,107.533 | -2.5% |
| 44 | Prepared verify | 42.500 | 38.537 | -9.3% |
| 65 | Import | 83.337 | 78.452 | -5.9% |
| 65 | Sign | 641.367 | 622.200 | -3.0% |
| 65 | Prepared verify | 60.329 | 55.616 | -7.8% |

Streaming the ordered hints into the same grouped codec increases prepared
verification to 39.505 / 57.381 microseconds, 2.5% / 3.2% slower than grouped
codecs alone. It is discarded. Early canonical rejection, signed decomposition,
wraparound and the existing final digest path remain unchanged.

## Isolated loops

A separate release-mode unit-test driver compares the original pending-bit
loops with fixed groups at compile-time widths, black-boxing inputs and outputs.
Each sample is 20,000 operations, with nine samples per row. Times are
median [minimum, maximum] nanoseconds for one polynomial. These exploratory
microbenchmarks are unpinned and support the whole-operation comparison above.

The exact driver is preserved in [ml-encoding-119-micro.rs](ml-encoding-119-micro.rs).
At experiment revision `b30c37a`, copy this artifact from the final revision and
include it immediately after `use super::*;` inside `native::algorithm::tests`:

```rust
include!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../benchmarks/data/ml-encoding-119-micro.rs"));
```

Run `cargo +1.97.1 test -p lean-ml-dsa --release --lib encoding_latency -- --ignored --nocapture`.
This restores the measured driver without exposing benchmark helpers in the
production API. Use the same `encoding_bench` example from the final revision
when rebuilding the historical whole-operation variants.

| Width | Scalar pack | Group pack | Scalar unpack | Group unpack |
| --- | ---: | ---: | ---: | ---: |
| 4 | 265 [260,299] | 84 [74,100] | 379 [292,497] | 125 [123,131] |
| 6 | 495 [491,496] | 158 [157,161] | 556 [550,558] | 207 [205,213] |
| 10 | 561 [357,568] | 85 [85,96] | 568 [482,764] | 112 [112,123] |
| 18 | 494 [494,502] | 121 [120,122] | 712 [710,721] | 219 [219,227] |
| 20 | 550 [548,563] | 111 [111,115] | 654 [629,766] | 138 [138,144] |

The isolated hint experiment uses 40 ordered positions over a deterministic
polynomial and the same grouped codec on both paths. The original two-pass
calculation takes 508 [500,516] / 455 [453,455] ns for 44/65; streaming takes
724 [722,727] / 681 [676,686] ns. Avoiding the high-byte array and repeated
decomposition does not outweigh its per-coefficient hint checks on this build.

## Code and stack

The example executable's `.text` section grows from 216,054 to 225,462 bytes
(+4.4%). The streamed experiment is 225,142 bytes. Unwind metadata gives the
following local stack allocations in bytes; these exclude saved registers and
callee frames and are not peak call-chain usage.

| Parameter | Function | Baseline | Grouped |
| --- | --- | ---: | ---: |
| 44 | Import | 20,600 | 20,576 |
| 44 | Sign | 16,360 | 16,344 |
| 44 | Verify | 8,968 | 9,160 |
| 65 | Import | 36,984 | 36,960 |
| 65 | Sign | 21,480 | 21,464 |
| 65 | Verify | 9,992 | 10,184 |

The streamed variant has the same local allocations as grouped codecs. Keep the
codec improvement despite its code-size and verification-frame cost because the
import, signing and prepared-verification reductions survive both final orders.
No 32-bit speed or stack improvement is claimed.

Validation includes independent bit-by-bit encoding fixtures for all five widths,
seeded exact public-key/signature comparisons for both parameter sets, canonical
hint rejection cases, and a no-default-features build for `thumbv7em-none-eabi`.

## Sparse hint correction

An experiment on `c00620b` replaced each hinted coefficient in the temporary
verification row with its corrected high part times 2γ₂. This lets verification
pack the high bits directly from the row as signing does, without checking a
hint cursor for every coefficient. It still decomposes hinted positions twice.

The same release example ran twice in grouped, sparse, sparse, grouped order.
Each cell lists all four run medians in microseconds in execution order for that
variant. These runs had substantial timing drift, including in unchanged import
and signing code, so compare only within this experiment.

| Parameter | Operation | Grouped | Sparse |
| --- | --- | --- | --- |
| 44 | Import | 76.843, 67.782, 63.556, 68.444 | 72.203, 63.358, 63.734, 63.862 |
| 44 | Sign | 2116.056, 1557.139, 1509.889, 1516.970 | 1653.370, 1521.626, 1527.497, 1523.007 |
| 44 | Prepared verify | 92.193, 52.695, 52.540, 53.349 | 57.166, 60.140, 53.750, 52.544 |
| 65 | Import | 130.400, 110.910, 112.409, 117.718 | 125.694, 118.695, 114.001, 110.436 |
| 65 | Sign | 1474.453, 865.263, 857.500, 866.616 | 916.866, 978.955, 872.170, 851.475 |
| 65 | Prepared verify | 102.167, 84.761, 76.785, 80.764 | 76.951, 80.388, 75.930, 78.396 |

Both executables have 225,462 bytes of `.text` and the same six local stack
allocations as the grouped column above. The sparse variant did not consistently
improve prepared verification for both parameter sets, so it was discarded.
