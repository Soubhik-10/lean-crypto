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
the public tree once. Supply all 40 message bytes using the application encoding.
Count every request against the limit of 130,687 per seed across all devices,
including repeated requests and failures.

The tree alone takes about 40 KiB inside `SigningKey`. If the key lives on the
stack, allow additional stack space for construction and signing. Check the
peak stack usage on your target, especially on embedded devices.

Use `signer.verifying_key()` to get the cached public key or
`sphincs::VerifyingKey::from(public_key)` to import one. `key.as_ref()` borrows
its 40 encoded bytes. Both keys report `Scheme::LeanSphincs160`. The signature
is 6,772 bytes. See [migration](../sphincs/MIGRATION.md) for archived records.

Enable `fast-keccak` for runtime dispatch to four-message leanSPHINCS hashing
on x86-64 with AVX2, AVX-512F and AVX-512VL. Other CPUs keep the fallback.
Builds already targeting all three features use the existing four-lane code.
The separate `asm-keccak` option enables assembly hashing. Neither option
enables `sphincs` when default features are off.

```sh
cargo run --release -p lean-crypto --features fast-keccak --example lean_sphincs
```

## ECDSA

| Feature | Standalone key in `lean-ecdsa` | Shared scheme | Raw signature |
| --- | --- | --- | --- |
| `p384` | `p384::SigningKey` | `Scheme::EcdsaP384` | 96 bytes |
| `p521` | `p521::SigningKey` | `Scheme::EcdsaP521` | 132 bytes |

Enable either feature or both. The curve modules are available under
`lean_crypto::ecdsa`. Pass a borrowed key and a mutable cryptographic RNG
to `ecdsa::RandomizedSigner::new(&key, &mut rng)`. Each `Signer::sign`
call advances that RNG through the standalone signing function. The
adapter borrows the RNG exclusively and cannot be shared across threads.

Add `native-sha2` alongside `p384` or `p521` to use the in-tree SHA-384
or SHA-512 implementation. For example, `--no-default-features --features
p384,native-sha2` selects only P-384. The backend feature alone enables
neither ECDSA nor a curve.

The shared traits take original messages and raw `r || s` signatures.
`verifying_key()` returns an uncompressed SEC1 point. Both compressed and
uncompressed `EncodedPoint` values implement `Verifier`. For exact-width
digests, use the curve's separate `sign_prehash` and `verify_prehash` APIs.

## Adapter verification

The [leanSPHINCS adapter proofs](../../formal/V160/Facade.lean) connect the
translated trait methods to the scalar signer and verifier. The
[DSA checker](../../formal/Dsa/README.md) reads compiler MIR for all five
ML-DSA and SLH-DSA parameter sets. It checks the scheme tags, key derivation
and forwarding of the original message with an empty context. For the
SHAKE-128s interoperability case this includes all 32 digest bytes.
Successful signatures verify under the stated backend contracts.
SHAKE-256s and SHAKE-256f use distinct types despite equal public-key widths.
See the [interoperability tests](tests/dsa.rs) and [benchmark commands](../../benchmarks).

## ECDSA facade checks

The [checker](../../scripts/check_ecdsa_facade.py) inspects the compiled
trait methods for each curve and hash backend. The [proofs](../../formal/Facade/Contracts.lean)
cover argument forwarding, RNG borrowing and error handling. Successful
verification depends on the [signing assumptions](../../formal/Facade/Signing.lean).
The model covers normal returns and makes no timing or entropy-quality claims.
