# Rust benchmark results

## AVX2 alignment follow-up

Measured 10 December 2026 against the saved binaries from
[`caff4aa`](https://github.com/Soubhik-10/lean-crypto/commit/caff4aaa2a5a8416492eb3653dc5c1aa7762327d).
The change aligns the private hash context to 64 bytes in AVX2 builds. Scheme
parameters, function bodies and signature bytes are unchanged. The resulting
SSE2 portable and assembly binaries are byte-for-byte identical to the baseline.

| AVX2 hashing | Verification time change | Signing time change | Key-generation time change |
| --- | ---: | ---: | ---: |
| RustCrypto | −5.94% | −1.36% | −1.74% |
| Assembly | −7.81% | −1.19% | −2.74% |

These are medians of nine paired, reference-controlled time changes per
configuration; negative means improvement. Each pair runs the saved baseline
and candidate in separate fresh processes, reversing their order in even pairs.
Both contain the same pinned beta.3 reference. Each process uses six samples
per operation, three shared fixtures, 100 ms warmup, a 10 ms adaptive batch
target and logical CPU 0. Compiler, optimization and CPU flags match the
baseline campaign below. No outliers are removed.

For each process, take the sample median for our operation and the reference's
matching operation. Each paired change is:

```text
100 * ((candidate_ours / candidate_reference) / (baseline_ours / baseline_reference) - 1)
```

Verification improved in all nine assembly pairs and eight of nine RustCrypto
pairs. Pair ranges are −13.63% to −1.06% and −10.95% to +0.58%, respectively.
Signing and key-generation results remain variable: for example, RustCrypto
key-generation changes range from −57.76% to +4.18%. Their small median gains
are not stable cross-process guarantees. Host/process timing conditions also
changed from the earlier full campaign, so its absolute timings remain separate.

The gain comes from changing AVX2 context layout and generated stack code;
the implementation still performs 829 logical permutations per valid signature.
An AVX2 context grows from 76 to 128 bytes, so a four-context array grows from
304 to 512 bytes. No heap allocation is added. SSE2 and ARM retain their earlier
layouts. Release tests pass in all four configurations (48 runtime tests total),
as do Clippy and formatting. Proof statements and function bodies are unchanged;
the source-verification workflow re-extracts changed source before certifying
the new revision.

[All 1,728 sample batches, per-pair changes, source patch and binary hashes](data/sphincs-avx2-alignment-2026-12-10.json)
are retained. This follow-up does not rerun aggregation, aggregate verification,
proving or batching ablations.

## Pinned beta.3 baseline campaign — 10 December 2026

The complete four-configuration campaign below predates the alignment follow-up.
Its original measurements are retained as baseline evidence.

The reference is unmodified leanVM
[`bindings-v0.23.0-beta.3`](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0-beta.3)
at `c61a17c4349fc810cb3715cf6d7ae71a871da365`. Both implementations use
36-byte keys/messages, 5,646-byte signatures and the same 11 fixtures. The
production SPHINCS source is
[`df2014e`](https://github.com/Soubhik-10/lean-crypto/commit/df2014e26db0a6804de25c5dd14d581187e2f3ff);
benchmark setup changes and exact source-file hashes are recorded with the data.

AMD Ryzen 9 8940HX, logical CPU 0, Rust 1.97.1 / LLVM 22.1.6, optimization
level 3, Thin LTO and one codegen unit. SSE2 uses `target-cpu=x86-64`; AVX2
uses `target-cpu=x86-64-v3`. The hashing label selects our Alloy backend;
the reference retains its own CPU-selected hashing implementation.

Each configuration has three fresh processes and 44 samples per operation per
process, with a 100 ms warmup and adaptive batches targeting 20 ms. Operation
order is randomized within each process. Fixture generation and exact key,
signature and verification comparisons happen before timing. All 132 samples
per operation are retained, with no outlier removal. Verification includes wire
conversion for the reference; its parsed-input control is retained separately.
Signing includes rebuilding the top tree, and key generation is not cached.

These are elapsed-time measurements, not CodSpeed simulation estimates.
Speedup is `reference / ours`; values below 1 mean our implementation is slower.

### Verification

| Configuration | Ours (µs) | Pinned beta.3 (µs) | Speedup |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 125.62 | 209.74 | 1.67x |
| SSE2, assembly | 122.24 | 209.06 | 1.71x |
| AVX2, RustCrypto | 72.95 | 176.97 | 2.43x |
| AVX2, assembly | 76.39 | 177.67 | 2.33x |

### Signing

| Configuration | Ours (ms) | Pinned beta.3 (ms) | Speedup |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 96.76 | 145.47 | 1.50x |
| SSE2, assembly | 94.21 | 145.02 | 1.54x |
| AVX2, RustCrypto | 54.58 | 52.11 | 0.95x |
| AVX2, assembly | 53.13 | 51.92 | 0.98x |

### Key generation

| Configuration | Ours (ms) | Pinned beta.3 (ms) | Speedup |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 80.39 | 127.21 | 1.58x |
| SSE2, assembly | 80.05 | 127.43 | 1.59x |
| AVX2, RustCrypto | 41.57 | 44.87 | 1.08x |
| AVX2, assembly | 41.53 | 44.91 | 1.08x |

### Variation and limits

The tables above pool all samples. The ranges below are the minimum and maximum
of our three process medians, not individual-call latency percentiles.

| Configuration | Verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 125.38–125.89 | 96.28–96.90 | 80.26–80.50 |
| SSE2, assembly | 122.05–122.46 | 94.18–94.26 | 79.99–80.18 |
| AVX2, RustCrypto | 71.89–78.94 | 53.70–61.81 | 41.10–48.71 |
| AVX2, assembly | 70.45–98.98 | 52.33–59.82 | 41.08–48.06 |

The AVX2 process variation is substantial and its cause is unresolved. The
small pooled AVX2 signing/key-generation margins are not stable cross-process
guarantees. The matching reference's AVX2 process medians vary by less than
1.9% for these operations. CPU frequency and temperature are not controlled,
and the SMT sibling is not reserved. Within-campaign bootstrap intervals do
not remove this process variation or establish results on other machines.

[All 12,672 sample batches, source hashes and build metadata](data/sphincs-beta3-2026-12-10.json)
include all rejection cases, parsed-input verification and the ecrecover
baseline.

```sh
bash benchmarks/compare.sh sphincs --session benchmarks/results/sphincs-beta3
bash benchmarks/run.sh report --measurements benchmarks/data/sphincs-beta3-2026-12-10.json
```

**Aggregation, aggregate verification and proving were not rerun.** Their
retained measurements below are older results against earlier revisions and
formats, not new beta.3 measurements. No batching ablation was rerun either.

## Historical native and aggregate campaign — 23 November 2026

These are older results for the references recorded below. Aggregation,
aggregate verification and proving were not rerun for the 10 December 2026
standalone beta.3 signature campaign. These aggregate timings do not measure
the current beta.3 proof format.

AMD Ryzen 9 8940HX, logical CPU 8, Linux/WSL2 x86_64, Rust 1.97.1 / LLVM
22.1.6, native CPU flags, thin LTO and one codegen unit. Signature/recovery
uses assembly Alloy Keccak and Clang 18.1.3 for the C recovery backend.

| Native API | lean-sphincs | Pinned leanVM | Speedup |
| --- | ---: | ---: | ---: |
| Verification | 38.56 µs | 128.86 µs | 3.34x |
| Signing | 93.23 ms | 127.25 ms | 1.36x |
| Key generation | 48.68 ms | 66.28 ms | 1.36x |

Native evm2 ecrecover is **26.69 µs** in the same campaign: our verification
uses 1.445x that CPU time and the reference uses 4.828x. This is the actual
C/libsecp256k1 provider, including compact signature recovery and address hashing.
All 132 samples per operation are retained across three fresh processes and
11 shared PQ fixtures. [Raw campaign and build metadata](data/native-2026-11-23.json).

### Historical aggregation results

The independent aggregate verifier's matching campaign uses three processes,
five rounds per process and 30 paired calls per round, retaining all 450 pairs
per workload/backend. The table uses assembly streaming hashes:

| Aggregate workload | lean-verifier (ms) | Pinned leanVM (ms) | Paired time reduction |
| --- | ---: | ---: | ---: |
| Leaf decoding + verification | 10.432 | 14.256 | 26.7% |
| Recursive decoding + verification | 14.951 | 20.017 | 25.0% |

Default hashing measured 10.425 / 14.318 ms and 14.828 / 19.876 ms,
respectively. The leaf contains two leanSPHINCS signatures; the recursive
parent retains one claim, at log-inverse-rate 1. Program preparation and
proving are untimed. [All paired samples](data/verifier-2026-11-23.json)
and [all four workloads](../crates/lean-verifier/README.md#validation-and-benchmarks).

```sh
bash benchmarks/compare.sh native --cpu 8 --cc clang --session benchmarks/results/signatures
bash benchmarks/compare.sh verifier --cpu 8 --session benchmarks/results/verifier
```

The signature reference remains `6a828ecf5b17d0dde4a38bf21d4e14b81d2d7f3b`;
the aggregate verifier uses `84780fb42667bc288c0e567c125b7e10479fb568`.
Each comparison uses identical inputs within its own pinned protocol.
Exact source/binary fingerprints, flags and dependency features are retained.
Frequency and temperature are not fixed, and the SMT sibling is not reserved.
Compare paired implementations within each campaign; Windows and Linux absolute
timings are separate measurements. [Shell options](SUITE.md).

## Historical Windows campaign — 18 November 2026

Measured 18 November 2026 on an AMD Ryzen 9 8940HX (16 cores / 32 threads),
Windows x86-64 MSVC, Rust 1.97.1 / LLVM 22.1.6. These are native CPU timings.

### Run comparisons

```sh
bash benchmarks/compare.sh native --session benchmarks/results/native-comparison
bash benchmarks/compare.sh backends --session benchmarks/results/backend-comparison
bash benchmarks/compare.sh hashes --session benchmarks/results/hash-comparison
```

Each command builds, runs and reports its selected comparison. See the
[shell presets](SUITE.md#compare-ours-leanvm-and-ecrecover) for plan-only,
compiler/CPU selection, longer runs and resume. Requires Linux/WSL and the
[listed tools](SUITE.md#requirements).

### Native APIs

| Operation | lean-sphincs | Unmodified leanVM | Speedup |
| --- | ---: | ---: | ---: |
| Verification | 36.907 µs | 119.276 µs | 3.23x |
| Signing | 88.25 ms | 118.68 ms | 1.34x |
| Key generation | 46.34 ms | 61.49 ms | 1.33x |

Each row compares the two libraries within the same build and campaign.
Verification is from the [batching audit](BATCHING.md); signing/key generation
are from the earlier [native API confirmation](data/ecrecover-2026-11-18.json).
Campaigns are kept separate. Each uses three processes, 132 samples per
operation and eleven shared signature fixtures.

Both libraries use release optimization, native CPU features, Thin LTO and one
codegen unit. Our build enables Alloy's assembly Keccak. leanVM uses its own
native Keccak implementation, including AVX-512 on this machine. Our verifier
groups four independent hashes; [the audit](BATCHING.md) checks parameter
equivalence and isolates batching and hash-backend gains.

### evm2 recovery

The recovery-provider audit uses 32 deterministic ECDSA signatures and eleven
PQ fixtures, with three processes and 132 retained samples per configuration.

| Configuration | Our verify (µs) | evm2 ecrecover (µs) | Verify / ecrecover |
| --- | ---: | ---: | ---: |
| Assembly Keccak + Clang C/libsecp256k1 | 36.843 | 25.634 | 1.437x |
| RustCrypto Keccak + Rust k256 | 40.663 | 50.646 | 0.803x |

The C backend is evm2's actual default provider through secp256k1 0.33.1 /
secp256k1-sys 0.14.1, compiled with Clang-cl 21.1.8. The alternative provider
uses k256 0.14.0. The earlier MSVC C build took 38.387 µs for recovery; compiler
choice materially affects the ratio. Component checks put Clang recovery at
25.399 µs, signature parsing at 0.018 µs and address hashing at 0.170 µs.

[Backend audit: every sample, source and compiler metadata](data/ecrecover-backend-audit-2026-11-18.json).

A separate confirmation compares upstream leanVM directly with the same evm2
provider. It retains 132 samples per operation/configuration over three fresh
processes and uses the existing fixed ECDSA fixture, checked against the
32-input corpus above.

### leanVM and ecrecover

| evm2 recovery backend | leanVM verify (µs) | evm2 ecrecover (µs) | Ratio |
| --- | ---: | ---: | ---: |
| Clang C/libsecp256k1 | 121.076 | 25.545 | 4.740x |
| Rust k256 | 119.701 | 50.825 | 2.355x |

[Every confirmation sample and build hash](data/leanvm-ecrecover-2026-11-18.json).
One control process measured our verifier at 52.141 µs instead of about 37 µs.
All its samples remain included. The cause is unresolved; the six later
batching-audit processes did not reproduce it. See [limits](BATCHING.md#limits).

### Gas references

| Reference | Verification charge | Source |
| --- | ---: | --- |
| Ecrecover precompile | 3,000 | [EIP-1108 calibration](https://eips.ethereum.org/EIPS/eip-1108#specification) |
| Native SECP256K1 | 2,800 | [Draft EIP-8141](https://eips.ethereum.org/EIPS/eip-8141) |
| Native leanSPHINCS | 12,600 | [Draft PR #12616](https://github.com/ethereum/EIPs/pull/12616), older 492-permutation pin |
| Updated leanSPHINCS suggestion | 13,200 | [Review for the 515-permutation layout](https://github.com/ethereum/EIPs/pull/12616#pullrequestreview-5920543343) |

```text
cpu_time_ratio = verify_time / ecrecover_time
time_equivalent_gas = reference_gas * cpu_time_ratio
checks_per_second_per_core = 1,000,000 / median_microseconds
relative_cpu_time_per_gas = cpu_time_ratio / (scheme_gas / reference_gas)
```

The fast C recovery control calibrates our verifier to approximately **4,312
gas** at the 3,000-gas anchor, or **4,024** at 2,800. The separate upstream
leanVM confirmation gives **14,219** and **13,271**, respectively. For upstream,
12,600 gas corresponds to 1.0533x the local CPU time per gas of the 2,800-gas
recovery reference.

These are local runtime calibrations. Native verification has a fixed protocol
charge; the Rust call does not consume gas according to its elapsed time.
Transaction data, dispatch, bandwidth, adversarial inputs and other machines
require separate evaluation. The draft format pin and price must also agree.

### Setup

| Component | Revision / setting |
| --- | --- |
| leanVM | `6a828ecf5b17d0dde4a38bf21d4e14b81d2d7f3b` |
| evm2 | `e681662b6d9ec59edafd112f7c8d64f49f1e6dd1` |
| Alloy core | `70a63bd609da78dcf03e593ae772fec883ce7768` |
| EthLib layout | `03547dd83f298a63e6dcceff0a0b75f6142490aa` |
| Rust flags | opt-level 3, target-cpu native, Thin LTO, one codegen unit |
| Process | CPU 8, AboveNormal priority, AC power, Balanced policy |

SMT sibling 9 is not reserved. Frequency and temperature are not fixed or
measured. Kernels warm up before timing, calibrate batches and randomize their
order within sampling rounds. Every sample is retained. Exact source/binary
hashes, commands and per-campaign settings are in the raw files.

Our verifier consumes signature bytes. Upstream receives keys/signatures parsed
before timing. evm2 includes compact-signature parsing, recovery, serialization
and address hashing; its provider is initialized before timing. No EVM dispatch
or aggregation proof work is included. Correctness checks and fixture setup are
outside the timed region.

Use the [shell suite](SUITE.md) for build/run/report commands. The historical
measurements above retain their original setup; the new beta.3 campaign is
reported separately at the start of this document.
[Raw-data index](data/INDEX.md) lists the retained datasets. [Archived reports](archive/README.md)
contain older matrices, prover measurements and implementation experiments.
