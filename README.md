# lean-crypto

Rust crates for ML-DSA, SLH-DSA, leanSPHINCS, ECDSA signatures and aggregate proofs.
Aggregate formats remain compatible with [leanVM beta.3](https://github.com/leanEthereum/leanVM/tree/c61a17c4349fc810cb3715cf6d7ae71a871da365).

| Crate | Purpose |
| --- | --- |
| [lean-crypto](crates/crypto) | Shared traits for leanSPHINCS, ML-DSA, SLH-DSA and optional ECDSA adapters |
| [lean-ml-dsa](crates/ml-dsa) | Pure ML-DSA-44 and ML-DSA-65 |
| [lean-slh-dsa](crates/slh-dsa) | Pure SLH-DSA-SHAKE-128s, 256s and 256f |
| [lean-sphincs](crates/sphincs) | Allocation-free key generation, deterministic signing and verification |
| [lean-shake](crates/shake) | Opt-in shared SHAKE128 and SHAKE256 streams |
| [lean-ecdsa](crates/ecdsa) | P-384/SHA-384 and P-521/SHA-512 key generation, signing and verification |
| [lean-aggregation](crates/aggregation) | Proof aggregation through the pinned leanVM backend |
| [lean-verifier](crates/verifier) | Independent native verification of the pinned aggregate protocol |

## Supported schemes

Sizes are raw encoded bytes. A seed is the secret input accepted by the signing API.

| Scheme | Security designation | Public key | Secret key / seed | Signature |
| --- | --- | ---: | ---: | ---: |
| [leanSPHINCS 144-bit](crates/sphincs) | 144-bit profile | 36 | 32-byte seed | 5,646 |
| leanSPHINCS 160-v1 | 160-bit profile | 40 | 32-byte seed | 6,772 |
| [ML-DSA-44](crates/ml-dsa) | NIST category 2 | 1,312 | 32-byte seed | 2,420 |
| ML-DSA-65 | NIST category 3 | 1,952 | 32-byte seed | 3,309 |
| [SLH-DSA-SHAKE-128s](crates/slh-dsa) | NIST category 1 | 32 | 64 | 7,856 |
| SLH-DSA-SHAKE-256s | NIST category 5 | 64 | 128 | 29,792 |
| SLH-DSA-SHAKE-256f | NIST category 5 | 64 | 128 | 49,856 |
| [ECDSA P-384/SHA-384](crates/ecdsa) | 192-bit classical | 49 / 97 (SEC1) | 48 | 96 |
| ECDSA P-521/SHA-512 | 256-bit classical | 67 / 133 (SEC1) | 66 | 132 |

NIST categories and standardized sizes follow [FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=25)
and [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53).
The leanSPHINCS numbers identify its parameter profiles. Expanded ML-DSA secret
key encodings are 2,560 / 4,032 bytes; this API takes 32-byte seeds instead.
The shared signing API enables ML-DSA and SLH-DSA with its optional
`ml-dsa` and `slh-dsa` features. Both use pure mode. For ECDSA, select
`p384` or `p521` independently and supply a cryptographic RNG to
[`RandomizedSigner`](crates/crypto#ecdsa).
ECDSA public-key sizes list compressed / uncompressed SEC1 encodings; the
classical security designations follow [NIST's comparable-strength table](https://csrc.nist.gov/csrc/media/projects/cryptographic-module-validation-program/documents/fips140-2/fips1402ig.pdf#page=126).

Start with the [leanSPHINCS signing example](crates/sphincs/README.md).
The default API signs exact 36-byte messages; callers must track its limit of
340,000 distinct messages per key. Enable the `lean-sphincs` crate's `v160`
feature for `lean_sphincs::v160`, compatible with leanVM v0.25.0 and exact
40-byte messages. Count all requests toward its 130,687 limit, including
repeats and failures.

All crates support `no_std` on Rust 1.90. Aggregation claims and the independent
verifier require `alloc`. The reference prover requires `std` and Rust 1.97.1.

`lean-ecdsa` supports P-384 with SHA-384 and P-521 with SHA-512. Their prehash
inputs are 48 and 64 bytes; raw `r || s` signatures are 96 and 132 bytes.
Curve arithmetic and ECDSA are implemented in-house; SHA-2 remains a supporting
dependency. Full curve implementations are dev-only references.
Both accept compressed or uncompressed SEC1 public keys. See the
[ECDSA guide](crates/ecdsa) for encoding sizes and the reference benchmark setup.

See [signing safeguards](SIGNING.md) for key ownership, public caches,
failure behavior and the limits of the implementation checks.

## Benchmarks

Each cell shows **lean-sphincs / leanVM beta.3**. Medians cover 88 batches
per case on an AMD Ryzen 9 8940HX with Rust 1.97.1, measured 10 December 2026.

| Configuration | Wire verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 126.00 / 212.33 | 96.95 / 145.11 | 80.66 / 127.20 |
| SSE2, assembly | 121.90 / 207.52 | 94.05 / 144.54 | 80.09 / 127.15 |
| AVX2, RustCrypto | 71.14 / 176.60 | 53.81 / 51.80 | 41.16 / 44.73 |
| AVX2, assembly | 68.87 / 178.80 | 52.68 / 52.19 | 41.37 / 45.06 |

The [benchmark report](benchmarks/README.md) includes raw data, timing ranges and
reproduction commands. [Aggregate measurements](benchmarks/README.md#historical-aggregation-results)
use an older proof format.

## Development

```sh
cargo test -p lean-sphincs --release --locked
cargo test --workspace --release --locked --all-features
cargo test --workspace --release --locked --no-default-features
cargo clippy --workspace --release --all-targets --all-features --locked -- -D warnings
cargo fmt --all --check
```

- [Differential tests](testing/README.md) and [fuzzing](fuzz/README.md)
- The [source certificate](formal/README.md) covers the recorded 144-bit sources.
- The [release workflow](.github/workflows/release.yml) publishes only `lean-sphincs`.

## License

MIT OR Apache-2.0. Current pinned leanVM fixtures retain the upstream
MIT/Apache-2.0 licenses. See their [provenance](crates/sphincs/tests/vectors/README.md).
