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

The in-tree FIPS 205 implementation handles all three parameter sets.
The implementation clears stored secret-key bytes and its randomized signing
input buffer. Signing returns a fixed-size signature
by value. Measure stack usage on the deployment target, especially in
debug builds.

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

The following host measurements use an Intel Core i5-1340P, Windows x86-64,
Rust 1.97.1, the default release target and 11 samples per operation. Times
are median milliseconds with the observed minimum and maximum in brackets.
Uncached and prepared signing use the same key, context and 64-byte messages,
with the order alternated between samples. Key generation computes the same
tree as the uncached final layer and gives an estimate of that layer's cost
before signing. Preparation uses preallocated storage.

| Parameter | Buffer bytes | Keygen, ms | Prepare, ms | Uncached sign, ms | Prepared sign, ms |
| --- | ---: | ---: | ---: | ---: | ---: |
| SHAKE-128s | 16,352 | 84.202 [83.039–88.048] | 84.608 [82.931–85.435] | 646.292 [643.443–648.674] | 561.221 [552.821–573.756] |
| SHAKE-256s | 16,320 | 82.439 [80.608–83.277] | 81.163 [80.224–85.682] | 984.830 [974.274–1050.424] | 900.999 [889.319–910.850] |
| SHAKE-256f | 960 | 4.947 [4.899–5.272] | 4.964 [4.922–6.139] | 103.601 [101.003–106.961] | 97.442 [96.540–98.495] |

The borrowed handle is 24 bytes on this host. As a proxy for the final XMSS
layer, key generation took about 13.0%, 8.4% and 4.8% as long as uncached
signing, respectively.
Dividing median preparation time by the difference in median signing time
gives an estimated break-even of about one signature for each variant on
this host. The range of observed times makes that estimate most useful as
a guide for repeated signing.

```sh
cargo +1.97.1 test --release --locked -p lean-slh-dsa --test top_tree_cache -- --ignored --nocapture --test-threads=1
```
