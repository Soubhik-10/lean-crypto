# lean-crypto

Rust implementations of leanSPHINCS signatures and leanVM aggregate verification,
using Alloy types. The current scheme and aggregate format match
[`bindings-v0.23.0-beta.3`](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0-beta.3),
pinned to [`c61a17c`](https://github.com/leanEthereum/leanVM/tree/c61a17c4349fc810cb3715cf6d7ae71a871da365).

| Crate | Purpose |
| --- | --- |
| [lean-sphincs](crates/sphincs) | Allocation-free key generation, deterministic signing and verification |
| [lean-aggregation](crates/aggregation) | Proof aggregation through the pinned leanVM backend |
| [lean-verifier](crates/verifier) | Independent native verification of the pinned aggregate protocol |

All three support `no_std`; aggregation claims and the independent verifier
use `alloc`. The library workspace supports Rust 1.90. The aggregation reference
backend requires `std` and Rust 1.97.1. The independent verifier requires
fingerprint-checked program data; see its crate README for setup.

## leanSPHINCS beta.3

| Parameter | Value |
| --- | --- |
| Secret seed | 32 bytes |
| Public key / message | 36 bytes each |
| Signature | 5,646 bytes |
| Hash | 18-byte truncated Keccak-256; SHAKE256 for secret derivation |
| FORS | 16 trees, height 10 |
| WOTS+C | 36 base-16 chains, target sum 340 |
| Hypertree | Heights 5/5/18; 1,024 retained top-tree leaves |
| Signing budget | 340,000 distinct messages per key |
| Valid verification | 812 Keccak calls, 829 permutations |

The [crate guide](crates/sphincs/README.md) documents the API and caller
requirements. The [canonical scheme](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean)
and [release pins](formal/upstream.json) define compatibility.

## Benchmarks

Measured 10 December 2026 on AMD Ryzen 9 8940HX, Rust 1.97.1, Thin LTO,
one codegen unit and logical CPU 0. Production source is
[`1619000`](https://github.com/Soubhik-10/lean-crypto/commit/1619000a4c36fdde7af30a16dd6119e71ddb06a5).
Each cell is **ours / pinned beta.3**, using the same 11 shared inputs.
Values are medians of all 88 batch samples per case across two fresh processes.

| Configuration | Wire verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 126.00 / 212.33 | 96.95 / 145.11 | 80.66 / 127.20 |
| SSE2, assembly | 121.90 / 207.52 | 94.05 / 144.54 | 80.09 / 127.15 |
| AVX2, RustCrypto | 71.14 / 176.60 | 53.81 / 51.80 | 41.16 / 44.73 |
| AVX2, assembly | 68.87 / 178.80 | 52.68 / 52.19 | 41.37 / 45.06 |

Verification and key generation are faster in all four pooled comparisons;
AVX2 signing is slightly slower. The full standalone suite covers 93 cases
per configuration and retains all 32,736 sample batches. Reference SSE2
RustCrypto wire-verification process medians vary by 7.15%; the
[detailed report](benchmarks/README.md) records boundaries, variation and limits.
These are host-specific elapsed-time measurements.

```sh
bash benchmarks/compare.sh sphincs-full --passes 2 \
  --session benchmarks/results/sphincs-beta3-full
```

Aggregation, aggregate verification and proving were not rerun. Their
[retained results](benchmarks/README.md#historical-aggregation-results) use
an older revision and proof format and are explicitly historical.

## Formal verification

The same production SPHINCS sources passed the
[complete source-verification gate](https://github.com/Soubhik-10/lean-crypto/actions/runs/48570014460).
The [current certificate guide](formal/Current/README.md) links the evidence
binding 14 production sources and five checked configurations: scalar through
AArch64 extraction, SSE2, AVX2, SSE2 with assembly hashing and AVX2 with
assembly hashing.

The proof establishes deterministic source functional refinement: translated
Rust key generation, bounded/default signing, decoding and public verification
agree with the canonical algorithms, including errors. It also covers the
successful-signature roundtrip, scalar/SIMD internals and observable error
methods. Lean kernel checks and negative controls audit the result.

The pinned Charon/Aeneas translation and documented standard-library,
Keccak, SHAKE256 and SIMD interface models remain trusted. Cryptographic
hardness and security-bound transfer, side channels, compiler/dependency
machine code, hardware correctness and performance are outside this proof.
Aggregation and the independent verifier do not have a complete Rust-source
refinement certificate. See the [formal overview](formal/README.md).

AI assistance contributed to implementation and proofs. Acceptance rests on
the specified claims, pinned pipeline and checked evidence.

## Development

```sh
cargo test --workspace --release --locked
cargo test --workspace --release --locked --all-features
cargo test --workspace --release --locked --no-default-features
cargo +1.90.0 check --workspace --locked --lib --no-default-features
cargo clippy --workspace --release --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --all-features --locked --document-private-items
cargo fmt --all --check
cargo deny --locked --all-features check
cargo machete --with-metadata
```

The benchmark, differential-test and fuzz packages have separate manifests and
lockfiles, keeping their dependencies out of the library workspace.

- [Implementation guide](docs/guide.md)
- [Conformance tests](testing/README.md) and [fuzzing](fuzz/README.md)
- [Benchmark setup and data](benchmarks/README.md)
- [Batching implementation](benchmarks/BATCHING.md)

## Releases

Push a tag matching the workspace version (for example, `v0.1.0`) on a commit
merged into `main`. The [release workflow](.github/workflows/release.yml) tests
and publishes `lean-sphincs` to crates.io, then creates a GitHub release.
`lean-aggregation` and `lean-verifier` remain unpublished.

For the first publication, set `CRATES_IO_INITIAL_TOKEN` in the GitHub `release`
environment to a short-lived crates.io token allowed to publish new crates.
Afterward, revoke the token, remove the secret and configure
[Trusted Publishing](https://crates.io/docs/trusted-publishing) for
`Soubhik-10/lean-crypto`, workflow `release.yml`, environment `release`.

## License

MIT OR Apache-2.0. Current pinned leanVM fixtures retain the upstream
MIT/Apache-2.0 licenses. See their [provenance](crates/sphincs/tests/vectors/README.md).
