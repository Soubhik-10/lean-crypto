# Historical leanSPHINCS beta.3 benchmarks

These measurements use the retired standalone 144-bit profile. They do not
describe the current 160-v1 implementation. The current benchmark harness uses
160-v1; no replacement measurements have been collected.

Measured 10 December 2026 using production source
[`1619000`](https://github.com/Soubhik-10/lean-crypto/commit/1619000a4c36fdde7af30a16dd6119e71ddb06a5)
against unmodified leanVM
[`bindings-v0.23.0-beta.3`](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0-beta.3),
pinned to `c61a17c4349fc810cb3715cf6d7ae71a871da365`.
Both implementations use 36-byte public keys/messages and 5,646-byte signatures.

## Results

Each cell is **lean-sphincs / pinned beta.3**. Medians retain all 88 samples
per case: 44 in each of two fresh processes. The primary table uses mixed-corpus
wire APIs, with the same 11 inputs for both implementations.

| Configuration | Wire verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 126.00 / 212.33 | 96.95 / 145.11 | 80.66 / 127.20 |
| SSE2, assembly | 121.90 / 207.52 | 94.05 / 144.54 | 80.09 / 127.15 |
| AVX2, RustCrypto | 71.14 / 176.60 | 53.81 / 51.80 | 41.16 / 44.73 |
| AVX2, assembly | 68.87 / 178.80 | 52.68 / 52.19 | 41.37 / 45.06 |

Verification and key generation are faster in all four pooled comparisons.
AVX2 signing is slightly slower. These rows are
`macro/{native,reference}/{verify_wire,sign,key_gen}/mixed` in the data.

### Native API and rejection controls

Our direct verifier borrows encoded bytes; the reference direct verifier
receives parsed inputs. Their separate timing cases do not include the
reference wire decoder. Late rejection changes the final authentication sibling
and exercises verification through the final root comparison.

| Configuration | Direct verification, ours / beta.3 (µs) | Late rejection, ours / beta.3 (µs) | evm2 recovery (µs) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 126.01 / 206.96 | 125.65 / 214.38 | 25.88 |
| SSE2, assembly | 122.00 / 206.92 | 122.01 / 207.87 | 25.79 |
| AVX2, RustCrypto | 71.14 / 176.81 | 69.75 / 176.09 | 25.89 |
| AVX2, assembly | 68.94 / 178.77 | 68.02 / 178.41 | 25.98 |

Individual-fixture APIs, direct signing/key generation, all eight rejection
paths and all hash lengths are in the [372-row summary](data/sphincs-beta3-full-1619000-2026-12-10-summary.csv).
The [measurement JSON](data/sphincs-beta3-full-1619000-2026-12-10.json) retains
every elapsed time, denominator, source hash, binary hash and build setting.

## Setup

| Setting | Value |
| --- | --- |
| CPU / affinity | AMD Ryzen 9 8940HX; logical CPU 0 |
| Compiler | Rust 1.97.1 / LLVM 22.1.6; GCC 13.3.0 for C dependencies |
| Optimization | Level 3, Thin LTO, one codegen unit |
| SSE2 / AVX2 targets | `-C target-cpu=x86-64` / `-C target-cpu=x86-64-v3` |
| Sampling | 44 samples × 2 processes per configuration; 100 ms warmup; 20 ms adaptive batch target |
| Inputs | Three pinned fixtures plus eight deterministic generated cases |
| Scope | Standalone signatures, rejection, hash kernels and evm2 recovery |

The Alloy hashing label selects RustCrypto or assembly for our implementation
and evm2 address hashing. leanVM retains its own CPU-selected implementation.
Process-global Keccak caching is disabled. Fixtures and exact public-key,
signature and verdict comparisons are checked outside timing. Signing rebuilds
the top tree; key generation is not cached. Wire cases include the reference
format conversions; direct signing/key generation return native results.

| Case group | Cases per configuration |
| --- | ---: |
| Direct native APIs, both implementations | 6 |
| Wire APIs and parsed-reference control over mixed inputs and three individual fixtures, plus recovery | 29 |
| Eight rejection paths, both implementations | 16 |
| Fourteen Keccak lengths × Alloy / reference single-state / reference batch | 42 |
| **Total** | **93** |

All four configurations therefore retain **32,736 sample batches**. The run
was originally planned for three passes; on request, passes 1 and 2 are used
uniformly for every configuration. All third-pass measurements are excluded.
No samples or outliers are removed from either retained pass. Operation order
is randomized within a process; configuration order rotates deterministically.

Hash lengths are `0, 32, 58, 62, 72, 76, 128, 132, 135, 136, 137, 328, 688, 4096`.
They include beta.3 node/encoding/parent preimages, randomizer/message hashing,
FORS/WOTS compression and Keccak rate boundaries. The 72-byte row is a generic
Keccak control, not an isolated SHAKE256 measurement; secret derivation is
included in signing/key generation. Batched reference hashes are normalized
per input and measure throughput rather than single-hash latency.

### Variation and limits

Ranges below are the minimum and maximum of our two process medians.

| Configuration | Wire verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 125.63–126.36 | 96.71–97.23 | 80.59–80.86 |
| SSE2, assembly | 121.85–121.95 | 93.81–94.17 | 80.01–80.12 |
| AVX2, RustCrypto | 71.01–71.25 | 53.76–53.88 | 41.10–41.19 |
| AVX2, assembly | 68.56–69.23 | 52.63–52.75 | 41.36–41.40 |

Reference SSE2 RustCrypto wire-verification process medians range from
206.63 to 221.40 µs, a 7.15% spread. All other primary-table process-median
spreads are below 1%. This is only two processes on one host. CPU frequency
and temperature are not controlled, and the SMT sibling is not reserved.
The cause of the reference variation is unresolved.

Reported percentiles describe batch averages, not individual-call latency.
Report replay also produces per-pass medians and reproducible 95% circular
block-bootstrap intervals using 2,000 resamples and blocks of ten within each
pass. With ten or fewer samples per pass, a block only rotates the samples.
The report preserves the medians and sets `median_ci95_ns` to `null` and
`bootstrap_resamples` to zero in `summary.json`.
The intervals do not capture all process or machine variation. These
elapsed-time results are separate from CodSpeed simulation and do not set a
consensus gas price or isolate an individual optimization's gain.

## Reproduce

```sh
# Inspect the full standalone matrix without running it.
bash benchmarks/compare.sh sphincs-full plan --passes 2

# Build, measure and report into a fresh session directory.
bash benchmarks/compare.sh sphincs-full --passes 2 \
  --session benchmarks/results/sphincs-beta3-full

# Regenerate every statistic from the committed data, without measuring again.
bash benchmarks/run.sh report \
  --measurements benchmarks/data/sphincs-beta3-full-1619000-2026-12-10.json
```

See the [suite guide](SUITE.md) for requirements, CPU/compiler selection,
timeouts and resume, and the [harness guide](evm2/README.md) for API boundaries.

## AVX2 alignment follow-up

The current production source includes the 64-byte context alignment.
The [earlier paired beta.3 experiment](data/sphincs-avx2-alignment-2026-12-10.json)
retains its nine process pairs per backend, source patch and binary hashes.
It is separate evidence and is not pooled into the current suite. The
[batching guide](BATCHING.md) explains the layout and stack-space tradeoff.

## Historical aggregation results

**Aggregation, aggregate verification and proving were not rerun.** The
retained aggregate-verifier measurements below were taken on 23 November 2026
against `84780fb42667bc288c0e567c125b7e10479fb568` and its older proof format.
They do not measure beta.3.

| Historical workload, assembly hashing | lean-verifier (ms) | Older leanVM (ms) |
| --- | ---: | ---: |
| Leaf decoding + verification | 10.432 | 14.256 |
| Recursive decoding + verification | 14.951 | 20.017 |

These are medians of round means over 450 paired calls per workload/backend.
The leaf contains two signatures; the recursive parent retains one claim;
both use log-inverse-rate 1. Program preparation and proving are untimed.
[Original samples and settings](data/verifier-2026-11-23.json) remain unchanged.
Older proving results remain in the [archive](archive/README.md).

Earlier signature campaigns, retired-parameter results and optimization
experiments are available through the [data index](data/INDEX.md). Their scores
are excluded from this current-version report.
