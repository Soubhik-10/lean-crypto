# lean-crypto

The `Signer` and `Verifier` traits support allocation-free signing and verification
with `no_std`. The default `sphincs` feature enables leanSPHINCS.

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
