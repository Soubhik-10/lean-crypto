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
