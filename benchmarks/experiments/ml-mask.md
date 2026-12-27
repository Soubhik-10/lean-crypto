# ML-DSA mask expansion

Keep both changes experimental. The grouped decoder cut the isolated
cost of decoding a polynomial by about 70–74%. For complete signing it
saved 1.9–3.9% across the tested messages using the median of paired
observations. Batching alone ranged from a 0.2% loss to a 5.3% saving.
Combining both saved 3.3–7.9% on SSE2 and 8.7–12.0% on AVX2, but added
5,920–8,816 bytes to the observed peak. The decoder alone is the better
candidate for a follow-up on hosts with limited stack space.

The [patch](ml-mask.patch) is confined to the experiment. Production
signing, cleanup, defaults and proof inputs stay unchanged. No formal
verification of these candidate paths is claimed.

## Timing

A cell gives median **microseconds per signature / per attempt**. The
second number divides the full call by its known attempt count, including
fixed setup and final encoding costs. The messages repeat the given byte
32 times with seed `[7; 32]`, empty context and deterministic signing.
Attempt counts include the successful trial and come from the existing
[retry diagnostics](../evm2/dsa/SIGNING_STACK.md).

| Target | ML-DSA | Byte | Attempts | Scalar | Groups | Batch | Both | Paired change, both | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| SSE2 | 44 | 1 | 4 | 163.0 / 40.7 | 157.7 / 39.4 | 161.4 / 40.4 | 149.7 / 37.4 | -7.9% | 8/8 |
| SSE2 | 44 | 9 | 1 | 46.7 / 46.7 | 45.6 / 45.6 | 46.3 / 46.3 | 44.0 / 44.0 | -6.1% | 7/8 |
| SSE2 | 44 | 17 | 19 | 727.6 / 38.3 | 696.7 / 36.7 | 716.8 / 37.7 | 677.6 / 35.7 | -6.9% | 7/8 |
| SSE2 | 65 | 1 | 1 | 64.9 / 64.9 | 63.5 / 63.5 | 64.3 / 64.3 | 62.7 / 62.7 | -3.3% | 8/8 |
| SSE2 | 65 | 9 | 3 | 170.1 / 56.7 | 165.0 / 55.0 | 168.4 / 56.1 | 159.0 / 53.0 | -6.0% | 8/8 |
| SSE2 | 65 | 17 | 14 | 752.5 / 53.8 | 727.5 / 52.0 | 752.0 / 53.7 | 712.8 / 50.9 | -5.3% | 7/8 |
| AVX2 | 44 | 1 | 4 | 102.0 / 25.5 | 98.7 / 24.7 | 96.9 / 24.2 | 90.8 / 22.7 | -9.9% | 8/8 |
| AVX2 | 44 | 9 | 1 | 29.1 / 29.1 | 28.2 / 28.2 | 28.4 / 28.4 | 26.1 / 26.1 | -10.5% | 8/8 |
| AVX2 | 44 | 17 | 19 | 457.3 / 24.1 | 442.1 / 23.3 | 435.7 / 22.9 | 403.7 / 21.2 | -12.0% | 8/8 |
| AVX2 | 65 | 1 | 1 | 40.6 / 40.6 | 39.0 / 39.0 | 39.3 / 39.3 | 37.0 / 37.0 | -8.7% | 8/8 |
| AVX2 | 65 | 9 | 3 | 107.2 / 35.7 | 102.1 / 34.0 | 104.3 / 34.8 | 97.0 / 32.3 | -9.6% | 8/8 |
| AVX2 | 65 | 17 | 14 | 472.3 / 33.7 | 465.1 / 33.2 | 462.1 / 33.0 | 429.2 / 30.7 | -10.1% | 8/8 |

[Raw samples](ml-mask.csv) contain all eight observations per case, each
the mean of 48 complete caller-buffer signatures. Order rotates each
round. Paired change is the median of the eight within-round relative
differences from scalar. The AVX2 combined path won all 48 comparisons.
On SSE2, some individual rounds were slower despite lower medians.

The [decoder samples](ml-unpack.csv) isolate one polynomial with the
packed input already available. Each observation averages 32,768 calls.
The binaries alternate which runs first each round. Values in the table
are medians in nanoseconds with the full range in parentheses.

| Target | Bits | Scalar | Grouped |
| --- | ---: | ---: | ---: |
| SSE2 | 18 | 414.5 (412–586) | 109.5 (107–113) |
| SSE2 | 20 | 441.5 (437–460) | 133 (131–136) |
| AVX2 | 18 | 321.5 (318–325) | 86 (85–87) |
| AVX2 | 20 | 342 (338–351) | 99.5 (98–102) |

## Storage

Observed whole-call stack peaks in bytes with the existing
[`mcount` probe](../evm2/dsa/signing_stack.rs) were identical across
the three messages within each row. The caller owns the destination and
prepared key. They describe these instrumented builds only.

| Target | ML-DSA | Scalar | Groups | Batch | Both |
| --- | ---: | ---: | ---: | ---: | ---: |
| SSE2 | 44 | 19088 | 19184 | 25520 | 25008 |
| SSE2 | 65 | 24224 | 24320 | 31680 | 31168 |
| AVX2 | 44 | 19504 | 19616 | 28336 | 27280 |
| AVX2 | 65 | 24608 | 24720 | 34480 | 33424 |

The linked timing executable includes the driver, both parameter sets,
signature checks and runtime. Its PE `.text` virtual size in bytes was
230750 / 231982 / 241582 / 238478 on SSE2 and
263982 / 265438 / 277998 / 272638 on AVX2, in the same column order.
This measures the change in the whole executable.

## Checks and reproduction

* Groups unpack four 18-bit values from nine bytes or two 20-bit values
  from five bytes at fixed offsets. Batch processes consecutive SHAKE256
  inputs in pairs or fours, with a scalar fifth stream for ML-DSA-65.
  No public matrix kernel changes. The state guard clears the vector
  state on drop. Packed bytes and destination polynomials use `Zeroizing`
  and temporary lane arrays are cleared after use. Compiler copies and
  internal permutation temporaries have no additional erasure guarantee.
* Each candidate compares every coefficient against independent bit
  indexing on the scalar stream, including a nonce carry and the last
  valid group. The existing forced-exhaustion test checks the unchanged
  sentinel. Each binary verifies its signatures and compares deterministic
  and fixed-entropy output to the unmodified build byte for byte. A failed
  entropy request leaves the output unchanged. The entropy checks require
  one 32-byte request per randomized call.
* The non-SIMD path was cross-compiled for `thumbv7em-none-eabi` with
  and without grouped decoding. That target was not timed.

Run the [driver](ml-mask.py) from the workspace root at `e284a29`
with the patch beside it. It stages a private copy of the ML-DSA source
in `target/ml-mask`. The recorded build used Cargo 1.97.1, nightly rustc
1.100.0 (f7575a9da), edition 2024, opt-level 3, no cross-crate LTO and
the default SHAKE provider. Instrumentation ran separately. The Cortex-M
build used rustc 1.97.1. Only request `x86-64-v3` on compatible hardware.

```powershell
python benchmarks/experiments/ml-mask.py build x86-64 x86-64-v3
python benchmarks/experiments/ml-mask.py fallback
python benchmarks/experiments/ml-mask.py measure x86-64 x86-64-v3
```

The Windows x64 run used logical CPU 2 on an Intel Core i5-1340P.
The machine was shared, so scheduling and clock variation can affect
small changes. The two target settings also change other generated code.
Compare variants within each target. The driver writes `samples.csv`
and `decode.csv` under `target/ml-mask`. The archived signing rows are
sorted by target, profile, message and mode.
