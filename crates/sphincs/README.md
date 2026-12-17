# lean-sphincs

Allocation-free, `no_std` key generation, deterministic signing and verification
for [leanVM bindings-v0.23.0-beta.3](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0-beta.3),
pinned to `c61a17c4349fc810cb3715cf6d7ae71a871da365`. The standard signing profile follows the [canonical leanSPHINCS specification](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean).

```rust
use lean_sphincs::{B256, Message, SignError, SigningKey, verify};

fn round_trip(seed: &B256, message: &Message) -> Result<(), SignError> {
    let signer = SigningKey::from_seed(seed);
    let signature = signer.sign(message)?;
    assert!(verify(&signer.public_key(), message, signature.as_slice()));
    Ok(())
}
```

The caller supplies a uniformly random 32-byte seed, keeps it secret and tracks
the lifetime budget of 340,000 distinct messages per key. Messages are exactly 36 bytes; transaction hashing
and integration-specific encoding are the caller's responsibility. Padding an
existing 32-byte digest is not an agreed protocol mapping.

| Item | Value |
| --- | --- |
| Public key | 36 bytes: `PK.seed[18] || PK.root[18]` |
| Message | 36 bytes |
| Signature | 5,646 bytes |
| Tree/chain hash | Keccak-256 truncated to 18 bytes |
| Secret derivation | SHAKE256, separate streams for key expansion, WOTS keys, FORS trees and top-tree surrogates |
| FORS | 16 trees of height 10 |
| WOTS+C | 36 base-16 chains, target sum 340 |
| Hypertree | Heights 5, 5, 18, bottom first. The key keeps 1,024 top-tree leaves |
| Valid verification | 812 Keccak-256 calls, 829 permutations |

This is an experimental SLH-DSA variant, rather than a standard FIPS 205
parameter set.

Verification streams signature fields and batches independent hashes on SSE2
or AVX2.
Reuse `SigningKey` to avoid rebuilding the public tree for each message. Its
inline cache occupies about 36 KiB. A stack-allocated key needs additional stack
space during construction and signing. Secret
derivation uses SHAKE256 independently of Alloy's optional global Keccak cache.
`asm-keccak` selects Alloy's assembly backend for Keccak hashing.

Tests compare key generation, complete deterministic signatures and rejection
verdicts against the immutable reference. Independent pinned fixtures include
target-sum violations whose hash paths otherwise recover the correct root.
Mutation tests cover every signature, key and message byte; allocation tests
cover all three public operations.

```sh
cargo test -p lean-sphincs --release
RUSTFLAGS='-C target-cpu=x86-64-v3' cargo test -p lean-sphincs --release --features asm-keccak
cargo check -p lean-sphincs --lib --no-default-features
cargo clippy -p lean-sphincs --all-targets --all-features -- -D warnings
```

The [source certificate](../../formal/Current/README.md) covers
deterministic functional refinement for scalar, SSE2, AVX2 and the two x86
assembly-hashing configurations. Its production-source hashes match
[`1619000`](https://github.com/Soubhik-10/lean-crypto/commit/1619000a4c36fdde7af30a16dd6119e71ddb06a5).
The guide documents the translation/library models and excludes cryptographic
hardness, side channels, machine-code correctness and performance claims.

## Benchmarks — 10 December 2026

Compared with the unmodified beta.3 reference pinned above on an AMD Ryzen 9
8940HX, Rust 1.97.1, Thin LTO, one codegen unit and logical CPU 0. Each cell
is **this crate / beta.3**, using the same 11 fixtures. Medians retain all 88
batch samples per case across two fresh processes. The production source
includes the AVX2 context alignment.

| Configuration | Wire verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 126.00 / 212.33 | 96.95 / 145.11 | 80.66 / 127.20 |
| SSE2, assembly | 121.90 / 207.52 | 94.05 / 144.54 | 80.09 / 127.15 |
| AVX2, RustCrypto | 71.14 / 176.60 | 53.81 / 51.80 | 41.16 / 44.73 |
| AVX2, assembly | 68.87 / 178.80 | 52.68 / 52.19 | 41.37 / 45.06 |

Verification and key generation are faster in all four pooled comparisons;
AVX2 signing is slightly slower. The [full report](../../benchmarks/README.md)
covers 93 cases per configuration and retains all 32,736 sample batches,
process ranges and exact build metadata. Aggregation, aggregate verification
and proving were not rerun; their published results remain historical.
