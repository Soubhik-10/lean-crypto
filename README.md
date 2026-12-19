# lean-crypto

Rust crates for leanSPHINCS and ECDSA signatures and leanVM aggregate proofs.
The aggregate backend is pinned to
[leanVM beta.3](https://github.com/leanEthereum/leanVM/tree/c61a17c4349fc810cb3715cf6d7ae71a871da365).

| Crate | Purpose |
| --- | --- |
| [lean-sphincs](crates/sphincs) | Allocation-free key generation, deterministic signing and verification |
| [lean-ecdsa](crates/ecdsa) | P-384/SHA-384 and P-521/SHA-512 key generation, signing and verification |
| [lean-aggregation](crates/aggregation) | Proof aggregation through the pinned leanVM backend |
| [lean-verifier](crates/verifier) | Independent native verification of the pinned aggregate protocol |

Start with the [signing example](crates/sphincs/README.md). leanSPHINCS signs
36-byte messages and produces 5,646-byte signatures. Callers must track the
limit of 340,000 distinct messages per key.
The `lean_sphincs::v160` API additionally supports leanVM v0.25.0 with 40-byte
messages and keys and 6,772-byte signatures. Count all requests toward its
130,687 limit, including repeats and failures. See the [crate guide](crates/sphincs)
for feature selection. Aggregate formats remain on beta.3.

All crates support `no_std` on Rust 1.90. Aggregation claims and the independent
verifier require `alloc`. The reference prover requires `std` and Rust 1.97.1.

`lean-ecdsa` supports P-384 with SHA-384 and P-521 with SHA-512. Their prehash
inputs are 48 and 64 bytes; raw `r || s` signatures are 96 and 132 bytes.
Both accept compressed or uncompressed SEC1 public keys. See the
[ECDSA guide](crates/ecdsa) for encoding sizes and the reference benchmark setup.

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
