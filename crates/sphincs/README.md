# lean-sphincs

Allocation-free, `no_std` key generation, deterministic signing and verification
for leanSPHINCS. The [aggregator](../aggregation) accepts the same
public keys, messages and signatures.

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

Reuse `SigningKey` to retain the public tree between messages. The tree uses
about 40 KiB inline. Allow additional stack for construction and signing.
See [migration](MIGRATION.md) for key rotation and archived records.

With `v160-parallel`, build a reusable pool with
`lean_sphincs::ThreadPoolBuilder::new().num_threads(4).build()?` and call
`signer.sign_parallel(&message, &pool)`. Pool setup requires `std` and
allocation. Serial and parallel calls share the same per-seed budget.

## Encoding and parameters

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

`shared-shake` selects the workspace SHAKE256 implementation for secret
derivation. `asm-keccak` enables assembly hashing. `fast-keccak` enables
the [four-message Keccak backend](../keccak) on supported x86-64 CPUs.

The [test vectors](tests/vectors/v160/README.md) cover signing, verification
and rejection cases. The [Lean checks](../../formal/V160/README.md) cover
scalar AArch64 operations, selected x86 paths and a model of parallel signing.
Optional hash backends have [separate contracts](../../formal/FastKeccak/README.md).
For standardized parameter sets, use [SLH-DSA](../slh-dsa).

The [native verifier](../verifier) checks protocol 13 proofs against
the expected public keys and messages.
