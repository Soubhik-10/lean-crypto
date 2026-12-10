# lean-sphincs

Allocation-free, `no_std` key generation, deterministic signing and verification
for [leanVM bindings-v0.23.0-beta.2](https://github.com/leanEthereum/leanVM/releases/tag/bindings-v0.23.0-beta.2),
pinned to `f0e952ad405402a2b092b39ba744c1efa8481ded`.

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
the lifetime signing budget. Messages are exactly 36 bytes; transaction hashing
and integration-specific encoding are the caller's responsibility. Padding an
existing 32-byte digest is not an agreed protocol mapping.

| Item | Value |
| --- | --- |
| Public key | 36 bytes: `PK.seed[18] || PK.root[18]` |
| Message | 36 bytes |
| Signature | 9,930 bytes |
| Tree/chain hash | Keccak-256 truncated to 18 bytes |
| Secret derivation | SHAKE256, one stream per WOTS key or FORS tree |
| FORS | 28 trees of height 10 |
| WOTS+C | 72 base-4 chains; target sum 142 |
| Hypertree | Heights 8, 8, 10, bottom first |
| Valid verification | 596 Keccak permutations |

The old 128-bit keys, messages and signatures are replaced outright. This crate
implements an experimental SLH-DSA variant, rather than a standard FIPS 205
parameter set.

Verification streams signature fields and batches independent hashes on SSE2
or AVX2. AVX2 handles the final eight chains of the 72-chain WOTS key explicitly.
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

The maintained mathematical specification is now leanVM's
[`Statement/LeanSphincs.lean`](https://github.com/leanEthereum/leanVM/blob/f0e952ad405402a2b092b39ba744c1efa8481ded/formal/Statement/LeanSphincs.lean).
EthLib removed its older SPHINCS formalization. The selected Lean algorithm
proofs and executable-model comparisons are described in
[the current formal gate](../../formal/Current/README.md).
The earlier complete Rust-source refinement certificate concerns the old source;
it does not certify the new SHAKE derivation, compressed addresses or SIMD tails.
Finite conformance tests do not establish all-input Rust-source equivalence or
transfer the upstream security theorem to this implementation.
