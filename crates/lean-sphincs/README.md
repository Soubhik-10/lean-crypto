# lean-sphincs

Allocation-free, `no_std` key generation, deterministic signing and verification
for [leanVM bindings-v0.23.0-beta.3](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0-beta.3),
pinned to `c61a17c4349fc810cb3715cf6d7ae71a871da365`. The standard signing profile follows the [canonical leanSPHINCS specification](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean).

```rust
use lean_sphincs::{B256, Message, SignError, key_gen, sign, verify};

fn round_trip(seed: &B256, message: &Message) -> Result<(), SignError> {
    let key = key_gen(seed);
    let signature = sign(seed, message)?;
    assert!(verify(&key, message, signature.as_slice()));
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

The old 128-bit keys, messages and signatures are replaced outright. This crate
implements an experimental SLH-DSA variant, rather than a standard FIPS 205
parameter set.

Verification streams signature fields and batches independent hashes on SSE2
or AVX2.
Signing caches about 36 KiB of public top-tree nodes on the stack. Secret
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

The [canonical Lean specification](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean)
defines the scheme. The [verification guide](../../formal/Current/README.md)
tracks the beta.3 comparisons and the pending all-input source certificate.

## Benchmarks — 10 December 2026

The AVX2-only context-alignment follow-up reduced reference-controlled
verification time by 5.9% with RustCrypto and 7.8% with assembly in nine
process pairs on this host. SSE2 binaries and ARM layout are unchanged.
The [paired results](../../benchmarks/README.md#avx2-alignment-follow-up)
include variation and the additional AVX2 stack-space cost. The table below
retains the full campaign's measurements before this optimization.

Compared with the unmodified beta.3 reference pinned above on an AMD Ryzen 9
8940HX, Rust 1.97.1, Thin LTO, one codegen unit and logical CPU 0. Each cell
is **this crate / beta.3**, using the same 11 fixtures. Medians retain all 132
batch samples per operation across three processes.

| Configuration | Wire verification (µs) | Signing (ms) | Key generation (ms) |
| --- | ---: | ---: | ---: |
| SSE2, RustCrypto | 125.62 / 209.74 | 96.76 / 145.47 | 80.39 / 127.21 |
| SSE2, assembly | 122.24 / 209.06 | 94.21 / 145.02 | 80.05 / 127.43 |
| AVX2, RustCrypto | 72.95 / 176.97 | 54.58 / 52.11 | 41.57 / 44.87 |
| AVX2, assembly | 76.39 / 177.67 | 53.13 / 51.92 | 41.53 / 44.91 |

Verification is faster in all four pooled comparisons; AVX2 signing is slightly
slower at the pooled median. Our AVX2 process medians vary substantially, so
small signing/key-generation margins are not stable cross-process guarantees.
The [full report](../../benchmarks/README.md) retains process ranges, all samples
and build metadata. Aggregation, aggregate verification and proving were not
rerun; their published results remain explicitly historical.
