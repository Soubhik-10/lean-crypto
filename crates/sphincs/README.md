# lean-sphincs

Allocation-free, `no_std` key generation, deterministic signing and verification
for leanSPHINCS 160-v1. The root API matches leanVM bindings v0.26.0 at
`5693a0f899bf77f02e59c567e88c8ac22302555a`.

```rust
use lean_sphincs::{B256, Message, SignError, SigningKey, verify};

fn round_trip(seed: &B256, message: &Message) -> Result<(), SignError> {
    let signer = SigningKey::from_seed(seed);
    let signature = signer.sign(message)?;
    assert!(verify(&signer.public_key(), message, signature.as_slice()));
    Ok(())
}
```

Supply a uniformly random secret 32-byte seed and the exact 40-byte message.
Count every signing request across all devices against the limit of 130,687
requests per seed, including repeated messages and failed requests. The crate
does not enforce this lifetime budget. Transaction hashing and application
message preparation belong to the caller.

The crate root re-exports `lean_sphincs::v160` even with default features
disabled. The `v160` Cargo feature remains available for compatibility and
has no effect on the selected profile. Callers migrating from the previous
root API must follow the [migration guide](MIGRATION.md) for key rotation,
message encoding and historical records.

With `v160-parallel`, construct a reusable pool with
`lean_sphincs::ThreadPoolBuilder::new().num_threads(4).build()?` and call
`signer.sign_parallel(&message, &pool)` on a cached 160-v1 key. Pool setup
requires `std` and allocation. The serial methods keep their allocation-free
behavior. All modes share the same per-seed request budget.

The parallel path splits each 32-leaf lower XMSS tree into four disjoint
eight-leaf subtrees. Each task has its own hash address. Only the task containing
the selected leaf records the lower authentication path. Each join waits for
both children and combines roots in index order. Randomizer and counter searches
stay serial and fail in the same order. The [parallel signing proof](../../formal/V160/README.md#parallel-cached-signing)
checks the path split, root order and final result with scalar kernels. It
assumes normal Rayon completion and ordered return of each pair.

`cargo bench -p lean-sphincs --bench keccak_backend --features v160-parallel`
compares one-shot, cached and 1/2/4-worker signatures before timing each input.
Pool construction is outside the measurements.

| Item | Value |
| --- | --- |
| Public key | 40 bytes, comprising a 20-byte seed and a 20-byte root |
| Message | 40 bytes |
| Signature | 6,772 bytes |
| Tree/chain hash | Keccak-256 truncated to 20 bytes |
| Secret derivation | SHAKE256 with separate derivation domains |
| Context | `leanSPHINCS:160-v1` |
| FORS | 17 trees of height 10 |
| WOTS+C | 40 base-16 chains, target sum 375 |
| Hypertree | Heights 5, 5, 20, with 1,024 retained top-tree leaves |

Reuse `SigningKey` to retain the public tree between messages. The tree uses
about 40 KiB inline, with additional stack needed during construction and
signing. Check peak stack use on the target before using a small stack.

`shared-shake` selects the workspace SHAKE256 implementation for secret
derivation. `asm-keccak` selects Alloy's assembly hashing. The opt-in `fast-keccak` feature
uses the original runtime-dispatched four-message AVX-512 kernel when supported,
with the portable implementation as fallback. It preserves signature bytes.
The [experiment](../keccak/README.md) records measurements and reproduction commands.

The [pinned vectors](tests/vectors/v160/README.md) cover current-profile signing,
verification and independent rejection cases. Tests also compare the current
reference in both directions and check that serial public operations allocate nothing.

The [160-v1 Lean checks](../../formal/V160/README.md) cover scalar AArch64
key generation, signing and verification against the reference, plus selected
x86 search contracts and a model of parallel signing. The scalar checks exclude
the optional hash backends. See the [four-lane Keccak checks](../../formal/FastKeccak/README.md)
for their separate scope. This crate implements an experimental SLH-DSA variant.
Use the SLH-DSA crate for standardized parameter sets.

[Aggregation](../aggregation) accepts signatures from this API. The
[native verifier](../verifier) checks protocol 13 proofs with the same
40-byte public keys and messages.
