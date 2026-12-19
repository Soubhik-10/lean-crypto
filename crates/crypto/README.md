# lean-crypto

The `Signer` and `Verifier` traits support allocation-free signing and verification
with `no_std`. The default `sphincs` feature enables leanSPHINCS.

Enable `ml-dsa` for [ML-DSA](../ml-dsa/README.md) or `slh-dsa` for
[SLH-DSA](../slh-dsa/README.md). With these keys, the traits
use the original message bytes and an empty context. Use the family API for
hedged signing or a nonempty context.

## leanSPHINCS

Run the example to sign a message and verify that changing one byte invalidates
the signature.

```sh
cargo run --release -p lean-crypto --example lean_sphincs
```

`SigningKey::from_seed` borrows a uniformly random 32-byte secret seed and builds
the public tree once. Reuse the signer for each domain-separated 36-byte message.
Track the limit of 340,000 distinct messages across all uses of a seed.

The tree alone takes about 36 KiB inside `SigningKey`. If the key lives on the
stack, allow additional stack space for construction and signing. Check the
peak stack usage on your target, especially on embedded devices.

Use `signer.verifying_key()` to get the cached public key or
`sphincs::VerifyingKey::from(public_key)` to import one. `key.as_ref()` borrows
its 36 encoded bytes. Both keys report `Scheme::LeanSphincs`.

Enable `asm-keccak` for assembly hashing. Disable default features to use
`Signer`, `Verifier` and `Scheme` without any dependencies.

## Signature operation benchmarks

Run `cargo bench --locked -p lean-crypto --no-default-features --features ml-dsa,slh-dsa --bench dsa`.
These local observations used Rust 1.97.1 on x86_64-pc-windows-msvc,
Core i5-1340P, the workspace bench profile (thin LTO, one codegen unit)
and no custom Rust flags. Each entry is the median of seven batches in
microseconds per operation. ML-DSA uses 32 operations per batch and measures
key generation from a supplied seed. SLH-DSA uses one operation per batch
and includes seed generation from a seeded ChaCha20 RNG. Signing varies the 32-byte message and
includes encoding. Verification checks a fixed valid signature with a prepared
public key. Both use an empty context. Timings are host-specific.

| Parameter set | Key generation (us) | Deterministic signing (us) | Verification (us) |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 126.1 | 329.7 | 30.3 |
| ML-DSA-65 | 134.8 | 551.1 | 48.4 |
| SLH-DSA-SHAKE-256s | 106,565 | 1,338,507 | 1,889 |
| SLH-DSA-SHAKE-256f | 7,715 | 135,654 | 4,083 |
