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
`SigningKey::from_bytes_checked` checks the length and recomputes the public
root for the selected parameter set without retaining a tree cache.
`SigningKey::try_from` checks only the length and trusts the embedded root.
Authenticate keys before either import. The root does not cover `SK.prf`. The backend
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

Use `sign_with_context_into` or `sign_randomized_into` to write into a buffer
of exactly the signature size. Errors leave the destination unchanged.
See [signing safeguards](../../SIGNING.md) and the [adapter proofs](../../formal/Dsa/README.md).

## Reuse the top XMSS tree

For repeated signing with one key, call `key.prepare(nodes)` with a mutable
byte slice of length `SigningKey::<P>::TOP_TREE_CACHE_LEN`. The resulting
`PreparedSigningKey` borrows both the key and the buffer, and provides the
same deterministic and randomized signing methods. Preparation checks the
computed root against the key's embedded public root. The buffer contains
public tree nodes below the root and stays read-only while borrowed. Signing
still computes the selected WOTS+ signature and uses the cache for its
authentication path. Use the uncached signing methods for one-shot signing
and when per-key storage is limited.
