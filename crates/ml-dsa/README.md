# lean-ml-dsa

Pure [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204) in `no_std` Rust.
The optional `ml-dsa` feature of `lean-crypto` reexports this API as `ml_dsa`.

| Parameter set | Raw public key | Signature |
| --- | ---: | ---: |
| `MlDsa44` | 1,312 bytes | 2,420 bytes |
| `MlDsa65` | 1,952 bytes | 3,309 bytes |

Generate a fresh 32-byte seed with a cryptographic random number generator.
Use `SigningKey::<MlDsa44>::from_seed(&seed)` to expand it once. Store the seed
as the secret key, protect it and erase your copy when done. The signing key
clears its stored secret material on drop. Use `verifying_key_ref()` to borrow
the prepared public key or `verifying_key()` to keep an independent copy.
Import raw public keys with
`VerifyingKey::<MlDsa44>::try_from(bytes)`. The parameter set is explicit.
Public keys and signatures use the raw FIPS encodings without DER headers.

Pass the original message bytes and a context of 0 to 255 bytes. The backend
applies the pure-mode framing and hashing. A supplied digest is itself the
message. HashML-DSA, transaction hashing and address derivation are outside
this API. To verify a Tempo ML-DSA-65 signature, pass its 32-byte digest
as the message with an empty context.

Prefer `sign_randomized(message, context, rng)` for hedged signing, especially
where side channels or fault attacks are a concern. It requires a cryptographic
RNG and propagates failure. `sign_with_context(message, context)` is deterministic.
Both use `verify_with_context(message, context, signature)`. The shared
`Signer` trait has no RNG input and uses deterministic signing with an empty
context. `Verifier` uses the same empty context.

Use `sign_with_context_into` or `sign_randomized_into` to write into a buffer
of exactly the signature size. Errors leave the destination unchanged.
See [signing safeguards](../../SIGNING.md) and the [adapter proofs](../../formal/Dsa/README.md).

## Public matrix expansion

ML-DSA expands the public matrix with two independent SHAKE128 streams on
x86-64 targets with SSE2 and four streams in builds explicitly targeting
AVX2. The build target determines the required CPU features. Other targets
use the scalar SHAKE128 sampler. Key encoding and signing randomness are
independent of the choice of matrix sampler.
