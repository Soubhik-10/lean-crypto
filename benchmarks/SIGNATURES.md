# Signature and hash benchmarks

Measured 28 December 2026 on an AMD Ryzen 9 8940HX at `3763732`.
[Reference comparisons](#reference-comparisons) ·
[Native times](#native-times) ·
[Standalone hashes](#standalone-keccak-and-shake)

[CSV with all 240 comparisons](data/signatures-matrix-2026-12-28.csv) ·
[16 raw JSON reports](data/signatures-matrix-2026-12-28.tar.gz) ·
[Initial three-fixture run](archive/SIGNATURES-INITIAL.md)

## Which hash feature helped?

**Fast Keccak improved all three leanSPHINCS operations in every pass.**
With fast Keccak alone, signing took 41.20 ms versus 119.33 ms by default.
Enabling shared SHAKE as well gave 41.21 ms. Shared SHAKE alone had mixed
effects across the signature profiles. RustCrypto took less time in 177 of
192 standalone SHAKE comparisons across lengths, builds and passes.

The table divides the default time by the feature build time within each
pass, then takes the median of the four ratios. Above 1× favors the feature
build. Parentheses give the number of passes in which it was faster.

| leanSPHINCS 160-v1 | Fast Keccak only | Shared SHAKE only | Both |
| --- | ---: | ---: | ---: |
| keygen | 3.09× (4/4) | 1.01× (2/4) | 3.11× (4/4) |
| sign | 2.92× (4/4) | 1.00× (2/4) | 2.92× (4/4) |
| verify | 2.24× (4/4) | 0.99× (1/4) | 2.24× (4/4) |

## Native times

Each time is the median of four pass medians. Lower is faster. The
leanSPHINCS signer starts from a seed. ML-DSA and SLH-DSA sign deterministically
with prepared keys. ECDSA signing uses randomized nonces. Verification
includes parsing public keys and signatures.

### Default and both features

The second row of each pair enables `fast-keccak` and `shared-shake`.
The first feature changes leanSPHINCS batch hashing. The second selects
in-house scalar SHAKE for the post-quantum schemes. The P-curves use the
same SHA-2 paths in every build and serve as controls.

| Scheme | Hash configuration | Keygen | Sign | Verify |
| --- | --- | ---: | ---: | ---: |
| leanSPHINCS-160-v1 | default | 108.24 ms | 119.33 ms | 160.57 µs |
| leanSPHINCS-160-v1 | in-house fast Keccak + SHAKE | 34.76 ms | 41.21 ms | 72.4 µs |
| ML-DSA-44 | default | 55.28 µs | 219.47 µs | 44.76 µs |
| ML-DSA-44 | in-house SHAKE | 55.85 µs | 215.72 µs | 46.21 µs |
| ML-DSA-65 | default | 92.81 µs | 283.24 µs | 73.45 µs |
| ML-DSA-65 | in-house SHAKE | 96.07 µs | 272.89 µs | 71.7 µs |
| SLH-DSA-SHAKE-128s | default | 49.68 ms | 393.62 ms | 420.11 µs |
| SLH-DSA-SHAKE-128s | in-house SHAKE | 48.7 ms | 401.86 ms | 426.55 µs |
| SLH-DSA-SHAKE-256s | default | 47.84 ms | 678.04 ms | 866.89 µs |
| SLH-DSA-SHAKE-256s | in-house SHAKE | 48 ms | 642.14 ms | 874.67 µs |
| SLH-DSA-SHAKE-256f | default | 3.02 ms | 64.06 ms | 1.75 ms |
| SLH-DSA-SHAKE-256f | in-house SHAKE | 2.93 ms | 69.06 ms | 1.81 ms |
| P-384 | SHA-384, default build | 303.72 µs | 334 µs | 420.34 µs |
| P-384 | SHA-384, second build | 299.99 µs | 333.07 µs | 419.69 µs |
| P-521 | SHA-512, default build | 450.67 µs | 541.42 µs | 656 µs |
| P-521 | SHA-512, second build | 452.21 µs | 553.56 µs | 664.72 µs |

### Fast Keccak only and shared SHAKE only

Each pair shows the Keccak-only build first. ML-DSA and SLH-DSA retain
their existing SIMD Keccak lanes in all four builds.

| Scheme | Hash configuration | Keygen | Sign | Verify |
| --- | --- | ---: | ---: | ---: |
| leanSPHINCS-160-v1 | in-house fast Keccak | 35.78 ms | 41.2 ms | 71.91 µs |
| leanSPHINCS-160-v1 | in-house SHAKE | 105.87 ms | 121.21 ms | 164.47 µs |
| ML-DSA-44 | default hashes, Keccak build | 54.25 µs | 216.33 µs | 46.05 µs |
| ML-DSA-44 | in-house SHAKE | 56.66 µs | 215.07 µs | 59.41 µs |
| ML-DSA-65 | default hashes, Keccak build | 92.81 µs | 280.55 µs | 73.24 µs |
| ML-DSA-65 | in-house SHAKE | 98.29 µs | 276.56 µs | 71.67 µs |
| SLH-DSA-SHAKE-128s | default hashes, Keccak build | 49.53 ms | 414.55 ms | 415.32 µs |
| SLH-DSA-SHAKE-128s | in-house SHAKE | 50.47 ms | 393.01 ms | 422.23 µs |
| SLH-DSA-SHAKE-256s | default hashes, Keccak build | 47.48 ms | 635.8 ms | 874.16 µs |
| SLH-DSA-SHAKE-256s | in-house SHAKE | 47.36 ms | 647.93 ms | 864.43 µs |
| SLH-DSA-SHAKE-256f | default hashes, Keccak build | 2.93 ms | 64.72 ms | 1.78 ms |
| SLH-DSA-SHAKE-256f | in-house SHAKE | 3.01 ms | 64.58 ms | 1.79 ms |
| P-384 | SHA-384, Keccak build | 301.5 µs | 332.51 µs | 418.91 µs |
| P-384 | SHA-384, SHAKE build | 301.74 µs | 342.94 µs | 417.35 µs |
| P-521 | SHA-512, Keccak build | 461.47 µs | 542.6 µs | 664.86 µs |
| P-521 | SHA-512, SHAKE build | 452.66 µs | 550.22 µs | 661.01 µs |

### ML-DSA randomized signing and 32-byte verification

Each cell shows **native / reference**. Randomized signing uses caller-owned
buffers with ChaCha20 on the native side and the AWS-LC internal RNG on the
reference side. The Tempo-style verification case uses the same precomputed
32-byte digest with an empty context. AWS-LC includes the length checks and
SPKI wrapping. It led on this verification case in all 112 measured rounds.

| Operation | Reference | Default | Fast Keccak | Shared SHAKE | Both |
| --- | --- | ---: | ---: | ---: | ---: |
| ML-DSA-44 randomized sign | AWS-LC | 176.77 µs / 67.92 µs | 191.68 µs / 71.26 µs | 183.07 µs / 70.64 µs | 173.43 µs / 69.46 µs |
| ML-DSA-65 randomized sign | AWS-LC | 297.10 µs / 101.16 µs | 302.88 µs / 100.71 µs | 293.03 µs / 101.38 µs | 295.89 µs / 98.42 µs |
| ML-DSA-65 verify 32 B | RustCrypto | 74.50 µs / 131.44 µs | 77.59 µs / 131.51 µs | 74.76 µs / 131.94 µs | 73.66 µs / 130.86 µs |
| ML-DSA-65 verify 32 B | AWS-LC | 74.50 µs / 28.75 µs | 77.59 µs / 28.63 µs | 74.76 µs / 29.42 µs | 73.66 µs / 28.85 µs |

## Reference comparisons

Each cell is the median of four matched **reference time / native time**
ratios. **2×** means native finished in half the time. 🔴 marks a faster
reference. These ratios can differ from dividing the times in the tables above.

ML-DSA signing is deterministic against RustCrypto and randomized against
AWS-LC. The verification column includes key and signature parsing. The
separate 32-byte digest case follows the four build tables.

### Fast Keccak and shared SHAKE

| Scheme | Reference | Keygen | Signing | Verification |
| --- | --- | ---: | ---: | ---: |
| leanSPHINCS 160-v1 | leanVM | **4.68×** | **4.40×** | **3.62×** |
| ML-DSA-44 | RustCrypto | 1.41× | 1.79× | 1.81× |
| ML-DSA-65 | RustCrypto | 1.35× | 1.81× | 1.83× |
| SLH-DSA-SHAKE-128s | RustCrypto | 1.80× | 1.76× | 1.59× |
| SLH-DSA-SHAKE-256s | RustCrypto | 1.78× | 1.67× | 1.65× |
| SLH-DSA-SHAKE-256f | RustCrypto | 1.82× | 1.58× | 1.58× |
| P-384 | RustCrypto | **2.02×** | 1.86× | 1.64× |
| P-521 | RustCrypto | 1.10× | 🔴 0.90× | 🔴 0.79× |
| ML-DSA-44 | AWS-LC | 🔴 0.34× | 🔴 0.40× | 🔴 0.38× |
| ML-DSA-65 | AWS-LC | 🔴 0.34× | 🔴 0.33× | 🔴 0.40× |

### Default

| Scheme | Reference | Keygen | Signing | Verification |
| --- | --- | ---: | ---: | ---: |
| leanSPHINCS 160-v1 | leanVM | 1.49× | 1.51× | 1.62× |
| ML-DSA-44 | RustCrypto | 1.45× | 1.84× | 1.84× |
| ML-DSA-65 | RustCrypto | 1.41× | 1.72× | 1.77× |
| SLH-DSA-SHAKE-128s | RustCrypto | 1.83× | 1.80× | 1.65× |
| SLH-DSA-SHAKE-256s | RustCrypto | 1.81× | 1.59× | 1.66× |
| SLH-DSA-SHAKE-256f | RustCrypto | 1.82× | 1.75× | 1.67× |
| P-384 | RustCrypto | **2.02×** | 1.86× | 1.60× |
| P-521 | RustCrypto | 1.10× | 🔴 0.92× | 🔴 0.79× |
| ML-DSA-44 | AWS-LC | 🔴 0.34× | 🔴 0.38× | 🔴 0.40× |
| ML-DSA-65 | AWS-LC | 🔴 0.35× | 🔴 0.34× | 🔴 0.39× |

### Fast Keccak only

| Scheme | Reference | Keygen | Signing | Verification |
| --- | --- | ---: | ---: | ---: |
| leanSPHINCS 160-v1 | leanVM | **4.52×** | **4.47×** | **3.72×** |
| ML-DSA-44 | RustCrypto | 1.51× | 1.74× | 1.81× |
| ML-DSA-65 | RustCrypto | 1.42× | 1.74× | 1.76× |
| SLH-DSA-SHAKE-128s | RustCrypto | 1.82× | 1.69× | 1.62× |
| SLH-DSA-SHAKE-256s | RustCrypto | 1.84× | 1.68× | 1.67× |
| SLH-DSA-SHAKE-256f | RustCrypto | 1.85× | 1.71× | 1.62× |
| P-384 | RustCrypto | **2.02×** | 1.90× | 1.62× |
| P-521 | RustCrypto | 1.08× | 🔴 0.92× | 🔴 0.80× |
| ML-DSA-44 | AWS-LC | 🔴 0.35× | 🔴 0.37× | 🔴 0.38× |
| ML-DSA-65 | AWS-LC | 🔴 0.35× | 🔴 0.33× | 🔴 0.39× |

### Shared SHAKE only

| Scheme | Reference | Keygen | Signing | Verification |
| --- | --- | ---: | ---: | ---: |
| leanSPHINCS 160-v1 | leanVM | 1.50× | 1.50× | 1.66× |
| ML-DSA-44 | RustCrypto | 1.43× | 1.79× | 1.48× |
| ML-DSA-65 | RustCrypto | 1.32× | 1.78× | 1.81× |
| SLH-DSA-SHAKE-128s | RustCrypto | 1.74× | 1.78× | 1.58× |
| SLH-DSA-SHAKE-256s | RustCrypto | 1.81× | 1.67× | 1.66× |
| SLH-DSA-SHAKE-256f | RustCrypto | 1.78× | 1.73× | 1.65× |
| P-384 | RustCrypto | **2.03×** | 1.81× | 1.59× |
| P-521 | RustCrypto | 1.10× | 🔴 0.92× | 🔴 0.79× |
| ML-DSA-44 | AWS-LC | 🔴 0.33× | 🔴 0.39× | 🔴 0.31× |
| ML-DSA-65 | AWS-LC | 🔴 0.33× | 🔴 0.35× | 🔴 0.40× |

Across four builds and four passes, native won all 16 comparisons for
each unmarked operation except SLH-DSA-SHAKE-256f verification, which
won 15 of 16. The reference won all 16 for each operation marked 🔴.
Only leanSPHINCS uses the fast Keccak feature. The P-curves use the same
SHA-2 paths across all builds.

### ML-DSA-65 verification of a 32-byte digest

| Reference | Default | Fast Keccak | Shared SHAKE | Both | Native faster |
| --- | ---: | ---: | ---: | ---: | ---: |
| RustCrypto | 1.75× | 1.67× | 1.76× | 1.76× | 16 / 16 |
| AWS-LC | 🔴 0.39× | 🔴 0.37× | 🔴 0.40× | 🔴 0.39× | 0 / 16 |

### Standalone Keccak and SHAKE

The same standalone implementations run in every build. Keccak ×4 compares
one four-message batch with four separate uncached Alloy calls. Its ratio
measures throughput per message. SHAKE sizes give input → output bytes.
The 74 → 800 case reads 20 bytes at a time. Other cases read 113 bytes at a time.
The last column counts passes with lower native times across all four builds.

| Workload | Reference | Default | Fast Keccak | Shared SHAKE | Both | Native faster |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Keccak-256 0 B | Alloy | 1.11× | 1.10× | 1.10× | 1.10× | 16 / 16 |
| Keccak-256 32 B | Alloy | 1.12× | 1.10× | 1.14× | 1.10× | 16 / 16 |
| Keccak-256 62 B | Alloy | 1.11× | 1.11× | 1.11× | 1.11× | 16 / 16 |
| Keccak-256 66 B | Alloy | 1.12× | 1.11× | 1.15× | 1.12× | 16 / 16 |
| Keccak-256 82 B | Alloy | 1.12× | 1.10× | 1.12× | 1.13× | 16 / 16 |
| Keccak-256 112 B | Alloy | 1.10× | 1.11× | 1.09× | 1.09× | 16 / 16 |
| Keccak-256 120 B | Alloy | 1.12× | 1.10× | 1.07× | 1.11× | 16 / 16 |
| Keccak-256 135 B | Alloy | 1.09× | 1.09× | 1.11× | 1.10× | 16 / 16 |
| Keccak-256 136 B | Alloy | 1.07× | 1.03× | 1.04× | 1.06× | 16 / 16 |
| Keccak-256 137 B | Alloy | 1.05× | 1.04× | 1.04× | 1.02× | 16 / 16 |
| Keccak-256 4096 B | Alloy | 1.04× | 1.05× | 1.05× | 1.05× | 16 / 16 |
| Keccak-256 ×4 62 B | Alloy | 7.26× | 7.64× | 7.40× | 7.27× | 16 / 16 |
| Keccak-256 ×4 66 B | Alloy | 7.36× | 7.40× | 7.41× | 7.55× | 16 / 16 |
| Keccak-256 ×4 82 B | Alloy | 7.39× | 7.30× | 7.34× | 7.32× | 16 / 16 |
| Keccak-256 ×4 112 B | Alloy | 7.35× | 7.23× | 7.41× | 7.58× | 16 / 16 |
| Keccak-256 ×4 120 B | Alloy | 7.21× | 7.29× | 7.45× | 7.38× | 16 / 16 |
| SHAKE128 32 → 64 | RustCrypto | 0.99× | 0.98× | 0.97× | 0.99× | 3 / 16 |
| SHAKE128 74 → 800 | RustCrypto | 0.92× | 0.92× | 0.91× | 0.91× | 0 / 16 |
| SHAKE128 167 → 169 | RustCrypto | 0.94× | 0.93× | 0.94× | 0.94× | 0 / 16 |
| SHAKE128 168 → 336 | RustCrypto | 0.98× | 0.94× | 0.95× | 0.94× | 1 / 16 |
| SHAKE128 169 → 167 | RustCrypto | 0.97× | 0.95× | 0.96× | 0.95× | 1 / 16 |
| SHAKE128 4096 → 4096 | RustCrypto | 0.97× | 0.95× | 0.94× | 0.94× | 0 / 16 |
| SHAKE256 32 → 64 | RustCrypto | 1.00× | 1.02× | 0.97× | 1.01× | 10 / 16 |
| SHAKE256 74 → 800 | RustCrypto | 0.92× | 0.89× | 0.92× | 0.90× | 0 / 16 |
| SHAKE256 135 → 137 | RustCrypto | 0.95× | 0.94× | 0.96× | 0.95× | 0 / 16 |
| SHAKE256 136 → 272 | RustCrypto | 0.96× | 0.94× | 0.95× | 0.97× | 0 / 16 |
| SHAKE256 137 → 135 | RustCrypto | 0.95× | 0.93× | 0.94× | 0.96× | 0 / 16 |
| SHAKE256 4096 → 4096 | RustCrypto | 0.97× | 0.96× | 0.96× | 0.97× | 0 / 16 |

## Method and limits

- Rust 1.97.1, Linux x86-64, `-Ctarget-cpu=x86-64`. The standalone ×4
  dispatcher selected AVX-512VL. See the [suite guide](SUITE.md#all-signature-profiles-and-hashes)
  for library versions, operation boundaries and input checks.
- Four passes ran concurrently on logical CPUs 6, 12, 22 and 28, each on
  a separate physical core. Within each pass, the builds ran sequentially
  on one CPU with five matched signature fixtures. Each build occupied each
  position once. Across passes, the signature corpus covered 20 distinct
  seeds and messages.
- Each process checked correctness, warmed up, calibrated and measured
  115 cases in seven randomized rounds. All 12,880 batch averages are retained.
  The four build configurations share some native measurements across
  references within each process.
- The host was virtualized. Wall-clock timestamps occasionally moved
  backward. Durations use a monotonic clock. Reconstruct the order with
  sample index and position, and the time per operation with
  `elapsed_ns / work_items`.
- CPU, inputs and concurrent load vary across passes. For example, default
  ML-DSA-44 deterministic signing ranged from 95.92 to 302.31 µs. Interpret
  small differences using matched passes. These are observations on one
  machine and do not establish performance on other CPUs.

## Reproduction

From the repository root, use four available CPUs on distinct physical
cores and a new output directory. The matrix command starts timing.

```sh
export RUSTFLAGS=-Ctarget-cpu=x86-64
bash benchmarks/compare.sh signatures matrix --cpu 6,12,22,28 --session benchmarks/results/signatures
```

To inspect the published pass medians and ranges without starting a benchmark,
extract the archived JSON files and run the report command.

```sh
mkdir -p benchmarks/results/published-signatures
tar -xzf benchmarks/data/signatures-matrix-2026-12-28.tar.gz -C benchmarks/results/published-signatures
bash benchmarks/compare.sh signatures report benchmarks/results/published-signatures
```
