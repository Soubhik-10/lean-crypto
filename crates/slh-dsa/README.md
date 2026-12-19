# lean-slh-dsa

Choose the parameter set explicitly when generating or importing keys. The two
256-bit variants use the same key lengths and their raw keys have no type tag.

| Parameter | Secret key bytes | Public key bytes | Signature bytes |
| --- | ---: | ---: | ---: |
| `Shake256s` | 128 | 64 | 29,792 |
| `Shake256f` | 128 | 64 | 49,856 |
| `Shake128s` | 64 | 32 | 7,856 |

`SigningKey::<P>::new` draws three independent seeds from the caller's
cryptographic RNG. Each seed is 32 bytes for the 256-bit variants and 16 bytes
for 128s. The secret key encodes
`SK.seed || SK.prf || PK.seed || PK.root`.
`SigningKey::try_from` checks the length and trusts the embedded public root.
Only import authenticated keys for the selected parameter set. The backend
erases the stored secret seeds on drop. Callers must protect and erase their
own copies, including any output of `SigningKey::to_bytes`.

`VerifyingKey::try_from` accepts raw `PK.seed || PK.root` bytes. Use `as_ref()`
to borrow the public key or signature encoding. Signatures use the
[FIPS 205](https://doi.org/10.6028/NIST.FIPS.205) format
`R || SIG_FORS || SIG_HT`.

Pass message and context bytes separately. Pure mode signs
`0x00 || len(context) || context || message`, with a one-byte context length.
Signing fails and verification returns false above 255 context bytes.
`sign_randomized` draws one seed's worth of fresh bytes per signature and
propagates RNG failure. `sign_with_context` uses the deterministic variant
with `PK.seed` as the optional randomness. Both use `verify_with_context`.

The `lean-crypto` feature `slh-dsa` provides deterministic `Signer` and
`Verifier` adapters with an empty context. For Tempo interoperability, pass
the 32-byte digest directly as the message to `Shake128s`. The adapter
performs no transaction hashing or HashSLH-DSA prehashing.

The `no_std` implementation uses stack space for the parsed and encoded
signature and intermediate values. Measure peak usage on your target before
deploying on small stacks. RustCrypto reports no independent audit of
`slh-dsa` 0.2.0.

## Stack observations

Observed high-water marks in KiB on a Core i5-1340P, Rust 1.97.1,
x86_64-pc-windows-msvc, thin LTO and one codegen unit. A fresh 8 MiB thread
ran each operation on a 32-byte message with empty context. Signing includes
`to_bytes()` and copying to a preallocated caller buffer. After each call,
Windows `VirtualQuery` counted committed writable stack pages, excluding guard
pages, at 4 KiB resolution. Totals include thread startup (8 KiB) and harness
overhead. These are observations for this build. Allow headroom and measure
on the deployment target, especially for debug builds.

| Parameter | Key generation | Sign and encode | Verify |
| --- | ---: | ---: | ---: |
| `Shake256s` | 12 | 164 | 80 |
| `Shake256f` | 12 | 260 | 120 |
| `Shake128s` | 8 | 56 | 24 |
