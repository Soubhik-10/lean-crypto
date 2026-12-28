# Signature and hash benchmarks

Measured on 28 December 2026 at `fec4d8a` on an AMD Ryzen 9 8940HX.
The [default report](data/signatures-default-2026-12-28.json.gz) and
[opt-in report](data/signatures-shared-fast-2026-12-28.json.gz) contain the
raw samples, binary hashes and unrounded summaries.

Each time pair is **native / reference**. The ratio divides the reference
median by the native median, so **above 1× favors native**. The Rounds
columns count how often native took less time in the same round, out of 21.
Each build uses its own reference measurements. Opt-in enables both
`shared-shake` and `fast-keccak`.

The largest change between builds was leanSPHINCS. Its signing median fell
from 111.94 ms to 36.91 ms. Against RustCrypto, native took less time for
all three operations on P-384, ML-DSA and SLH-DSA. RustCrypto led on P-521
signing and verification. AWS-LC had the lowest ML-DSA key generation,
randomized signing and verification times.

## Signatures

Key generation and signing use milliseconds for leanSPHINCS and SLH-DSA.
All other signature times, including every verification, use microseconds.
Verification includes parsing the encoded key and signature. The reference
is leanVM bindings v0.26.0 for leanSPHINCS 160-v1 and RustCrypto for the
other profiles in this table. All SLH-DSA profiles use SHAKE. The ML-DSA
and SLH-DSA signing rows use deterministic signatures with prepared keys.
leanSPHINCS signs from the seed. ECDSA signing uses randomized nonces.

| Operation | Default | Ratio | Rounds | Opt-in | Ratio | Rounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| leanSPHINCS keygen (ms) | 98.58 / 151.72 | 1.54× | 15 | 31.18 / 145.36 | 4.66× | 21 |
| leanSPHINCS sign (ms) | 111.94 / 175.12 | 1.56× | 15 | 36.91 / 164.69 | 4.46× | 21 |
| leanSPHINCS verify | 154.56 / 246.26 | 1.59× | 15 | 65.78 / 236.91 | 3.60× | 21 |
| ML-DSA-44 keygen | 49.41 / 73.86 | 1.49× | 18 | 47.88 / 70.48 | 1.47× | 17 |
| ML-DSA-44 sign | 129.34 / 231.91 | 1.79× | 21 | 126.51 / 225.75 | 1.78× | 21 |
| ML-DSA-44 verify | 40.85 / 75.49 | 1.85× | 21 | 40.35 / 73.94 | 1.83× | 21 |
| ML-DSA-65 keygen | 84.11 / 119.39 | 1.42× | 16 | 80.48 / 115.49 | 1.43× | 16 |
| ML-DSA-65 sign | 113.57 / 212.90 | 1.87× | 21 | 110.26 / 209.17 | 1.90× | 21 |
| ML-DSA-65 verify | 66.66 / 118.49 | 1.78× | 21 | 64.85 / 114.81 | 1.77× | 21 |
| SLH-DSA 128s keygen (ms) | 45.88 / 87.80 | 1.91× | 21 | 44.38 / 80.58 | 1.82× | 21 |
| SLH-DSA 128s sign (ms) | 363.03 / 647.14 | 1.78× | 20 | 354.06 / 611.17 | 1.73× | 15 |
| SLH-DSA 128s verify | 382.91 / 623.36 | 1.63× | 21 | 367.19 / 599.93 | 1.63× | 21 |
| SLH-DSA 256s keygen (ms) | 45.16 / 81.52 | 1.81× | 21 | 42.56 / 77.47 | 1.82× | 21 |
| SLH-DSA 256s sign (ms) | 587.56 / 993.12 | 1.69× | 21 | 562.56 / 935.19 | 1.66× | 18 |
| SLH-DSA 256s verify | 824.28 / 1396.8 | 1.69× | 20 | 796.05 / 1320.3 | 1.66× | 18 |
| SLH-DSA 256f keygen (ms) | 2.79 / 5.11 | 1.83× | 21 | 2.66 / 4.85 | 1.82× | 21 |
| SLH-DSA 256f sign (ms) | 58.28 / 103.28 | 1.77× | 21 | 56.11 / 97.75 | 1.74× | 19 |
| SLH-DSA 256f verify | 1631.9 / 2748.1 | 1.68× | 20 | 1580.4 / 2615.8 | 1.66× | 18 |
| P-384 keygen | 286.05 / 558.71 | 1.95× | 21 | 273.03 / 548.55 | 2.01× | 21 |
| P-384 sign | 313.63 / 573.59 | 1.83× | 21 | 302.25 / 562.28 | 1.86× | 21 |
| P-384 verify | 392.50 / 619.43 | 1.58× | 21 | 376.90 / 605.68 | 1.61× | 21 |
| P-521 keygen | 426.25 / 458.91 | 1.08× | 18 | 411.76 / 451.35 | 1.10× | 21 |
| P-521 sign | 509.16 / 469.61 | 0.92× | 1 | 490.29 / 448.44 | 0.91× | 0 |
| P-521 verify | 612.45 / 481.32 | 0.79× | 1 | 596.71 / 470.51 | 0.79× | 0 |

## ML-DSA with AWS-LC

These times use microseconds. The signing rows use randomized signing into
reused output buffers. Native uses ChaCha20 and AWS-LC uses its internal RNG.
The RustCrypto signing rows above use deterministic signing. Key generation
and verification reuse the same native measurements for both references.

| Operation (µs) | Default | Ratio | Rounds | Opt-in | Ratio | Rounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| ML-DSA-44 keygen | 49.41 / 16.70 | 0.34× | 0 | 47.88 / 16.13 | 0.34× | 0 |
| ML-DSA-44 sign | 166.76 / 64.67 | 0.39× | 0 | 167.98 / 62.40 | 0.37× | 0 |
| ML-DSA-44 verify | 40.85 / 16.51 | 0.40× | 0 | 40.35 / 16.07 | 0.40× | 0 |
| ML-DSA-65 keygen | 84.11 / 30.06 | 0.36× | 0 | 80.48 / 29.39 | 0.37× | 0 |
| ML-DSA-65 sign | 283.01 / 90.94 | 0.32× | 0 | 266.82 / 90.52 | 0.34× | 0 |
| ML-DSA-65 verify | 66.66 / 26.35 | 0.40× | 0 | 64.85 / 25.81 | 0.40× | 0 |

### ML-DSA-65 verification over a 32-byte digest

This case follows Tempo's empty-context verification workload. AWS-LC
includes the length checks and SPKI wrapping. All three implementations
receive the same precomputed digest. Transaction processing is excluded.

| Reference (µs) | Default | Ratio | Rounds | Opt-in | Ratio | Rounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| RustCrypto | 67.02 / 118.78 | 1.77× | 21 | 64.85 / 115.03 | 1.77× | 21 |
| AWS-LC | 67.02 / 26.71 | 0.40× | 0 | 64.85 / 26.38 | 0.41× | 0 |

## Keccak-256

Times are nanoseconds per message against uncached Alloy. Each ×4 case
compares one four-message batch with four separate calls. Both builds used
AVX-512VL for the standalone ×4 kernel. `fast-keccak` controls dispatch
inside leanSPHINCS.

| Bytes | Default | Ratio | Rounds | Opt-in | Ratio | Rounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 261.59 / 286.28 | 1.09× | 19 | 251.59 / 276.92 | 1.10× | 21 |
| 32 | 262.53 / 293.34 | 1.12× | 20 | 252.40 / 279.89 | 1.11× | 21 |
| 62 | 263.44 / 290.13 | 1.10× | 21 | 253.96 / 279.81 | 1.10× | 21 |
| 66 | 260.93 / 292.60 | 1.12× | 21 | 252.97 / 282.11 | 1.12× | 21 |
| 82 | 265.10 / 294.05 | 1.11× | 21 | 255.05 / 280.13 | 1.10× | 21 |
| 112 | 264.43 / 293.28 | 1.11× | 21 | 256.06 / 280.87 | 1.10× | 21 |
| 120 | 266.57 / 292.91 | 1.10× | 19 | 255.37 / 280.80 | 1.10× | 21 |
| 135 | 263.47 / 286.95 | 1.09× | 20 | 255.50 / 275.15 | 1.08× | 21 |
| 136 | 514.06 / 544.01 | 1.06× | 18 | 494.81 / 518.34 | 1.05× | 21 |
| 137 | 508.54 / 538.15 | 1.06× | 20 | 495.10 / 509.16 | 1.03× | 21 |
| 4096 | 7891.7 / 8327.5 | 1.06× | 20 | 7607.0 / 7969.7 | 1.05× | 21 |
| 62 ×4 | 38.76 / 292.15 | 7.54× | 21 | 38.16 / 284.94 | 7.47× | 21 |
| 66 ×4 | 38.82 / 298.47 | 7.69× | 21 | 38.65 / 287.71 | 7.44× | 21 |
| 82 ×4 | 39.31 / 302.42 | 7.69× | 21 | 38.86 / 287.18 | 7.39× | 21 |
| 112 ×4 | 38.98 / 300.72 | 7.72× | 21 | 38.60 / 284.29 | 7.36× | 21 |
| 120 ×4 | 39.34 / 297.35 | 7.56× | 21 | 38.80 / 286.60 | 7.39× | 21 |

## SHAKE

Times are nanoseconds per stream against RustCrypto. Sizes are input and
output bytes. Updates use 97-byte chunks. Reads use 113-byte chunks except
for 74 → 800, which uses 20-byte chunks.

| Input → output | Default | Ratio | Rounds | Opt-in | Ratio | Rounds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SHAKE128 32 → 64 | 283.52 / 284.52 | 1.00× | 12 | 273.64 / 271.04 | 0.99× | 3 |
| SHAKE128 74 → 800 | 1507.0 / 1397.0 | 0.93× | 1 | 1440.0 / 1335.1 | 0.93× | 0 |
| SHAKE128 167 → 169 | 576.51 / 549.07 | 0.95× | 1 | 551.09 / 521.60 | 0.95× | 0 |
| SHAKE128 168 → 336 | 836.93 / 805.73 | 0.96× | 2 | 810.96 / 767.42 | 0.95× | 1 |
| SHAKE128 169 → 167 | 572.07 / 550.48 | 0.96× | 2 | 551.01 / 526.29 | 0.96× | 0 |
| SHAKE128 4096 → 4096 | 13413 / 13018 | 0.97× | 1 | 12905 / 12293 | 0.95× | 0 |
| SHAKE256 32 → 64 | 283.74 / 285.78 | 1.01× | 12 | 272.88 / 271.41 | 0.99× | 7 |
| SHAKE256 74 → 800 | 1755.4 / 1614.0 | 0.92× | 0 | 1698.0 / 1537.8 | 0.91× | 0 |
| SHAKE256 135 → 137 | 569.49 / 547.18 | 0.96× | 0 | 549.90 / 519.65 | 0.94× | 0 |
| SHAKE256 136 → 272 | 832.04 / 814.31 | 0.98× | 1 | 800.20 / 772.87 | 0.97× | 1 |
| SHAKE256 137 → 135 | 567.42 / 548.55 | 0.97× | 1 | 547.25 / 526.27 | 0.96× | 0 |
| SHAKE256 4096 → 4096 | 16619 / 16037 | 0.97× | 1 | 15837 / 15357 | 0.97× | 0 |

## Variation across rounds

The table shows the middle 50% of native batch averages for cases where
the interquartile range exceeded half the median in either build. The
endpoints are the sixth and sixteenth sorted observations out of 21.

| Operation | Default P25–P75 | Opt-in P25–P75 |
| --- | ---: | ---: |
| leanSPHINCS keygen (ms) | 97.75–176.19 | 31.11–31.34 |
| leanSPHINCS sign (ms) | 111.17–199.24 | 36.72–37.00 |
| leanSPHINCS verify (µs) | 147.45–262.98 | 65.51–66.12 |
| ML-DSA-44 verify (µs) | 39.93–65.58 | 39.93–40.66 |
| ML-DSA-65 verify 32-byte digest (µs) | 65.76–108.71 | 64.49–66.09 |
| SLH-DSA 128s sign (ms) | 353.15–613.09 | 349.88–617.79 |
| SLH-DSA 128s verify (µs) | 372.68–598.71 | 365.95–595.31 |
| SLH-DSA 256s sign (ms) | 582.03–936.63 | 559.11–934.89 |

## Measurement conditions

Both builds ran sequentially on logical CPU 6 in a virtualized Linux
environment with Rust 1.97.1. Each process checked the fixtures, warmed up
and calibrated each case, then randomized the order of all 115 cases in each
round. Medians use all 21 batch averages per case. The 60 pairs share some
native rows. See the [suite guide](SUITE.md#all-signature-profiles-and-hashes)
for dependencies, fixture checks and operation boundaries.

The host wall clock stepped backward during sampling. The runner uses
`Instant` for elapsed time. Use round index and order for sequencing and
`elapsed_ns / work_items` for timing. These observations come from one
process per build on one machine. Small differences can reflect run variation.
The two builds change both features together, so this comparison cannot
isolate the contribution of either one.

## Reproduction

Run from the repository root on a host with CPU 6 available, or replace
the CPU number in both commands with the same available CPU.

```sh
export RUSTFLAGS=-Ctarget-cpu=x86-64
bash benchmarks/compare.sh signatures run --cpu 6 > default.json
bash benchmarks/compare.sh signatures run --cpu 6 --features shared-shake,fast-keccak > shared-fast.json
```
