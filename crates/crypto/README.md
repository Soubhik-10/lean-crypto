# lean-crypto

The `Signer` and `Verifier` traits support allocation-free signing and verification
with `no_std`. The default `sphincs` feature enables leanSPHINCS.

Run the example to sign a message and verify that changing one byte invalidates
the signature.

```sh
cargo run --release -p lean-crypto --example lean_sphincs
```

`SigningKey` borrows a uniformly random 32-byte secret seed. The caller prepares
the exact 36-byte message and tracks the limit of 340,000 distinct messages per
seed. Both keys report `Scheme::LeanSphincs`. To verify with an existing public
key, use `sphincs::VerifyingKey(public_key)`.

Enable `asm-keccak` for assembly hashing. Disable default features to use
`Signer`, `Verifier` and `Scheme` without any dependencies.
