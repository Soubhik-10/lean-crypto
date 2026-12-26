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

## FORS leaf batching

On x86-64 with SSE2, signing groups adjacent leaves within each FORS tree.
Other targets retain the scalar builder. Each group
derives the lane secrets, saves the selected secret, and hashes the lane values
into leaves. It feeds those leaves in order into the existing tree reduction.
SHAKE256 absorbs the public seed and complete address with distinct PRF and
leaf domains. Tree-global positions, authentication path and root order follow
the scalar path. The signer clears the named secret buffers, extracted
words and permutation state. It falls back to scalar for incomplete groups
and retains at most two or four computed leaves at a time, depending on the
build. The real tree sizes are multiples of both widths.

Run the following in a shell with Rust 1.97.1 and an x86-64 CPU. Use the
AVX2 flags only on hosts that support AVX2.

```sh
RUSTFLAGS="-C target-cpu=x86-64" cargo +1.97.1 test --locked --release -p lean-slh-dsa --lib scalar_agreement

RUSTFLAGS="-C target-cpu=x86-64" cargo +1.97.1 test --locked --release -p lean-slh-dsa --lib signing_profile -- --ignored --nocapture

RUSTFLAGS="-C target-cpu=x86-64 -C target-feature=+avx2" cargo +1.97.1 test --locked --release -p lean-slh-dsa --lib signing_profile -- --ignored --nocapture
```

### Signing with batched WOTS+ in both paths

Median milliseconds over seven pairs on one Ryzen 9 8940HX core with Rust
1.97.1 release. Each pair alternates order and uses the same 64-byte message.
Only FORS leaf batching changes within each build. The test compares the
complete signatures after timing each pair.

| Build | Parameter set | Scalar FORS | Batched FORS | Scalar signing | Batched signing | Signing time saved |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| x86-64 | SHAKE-128s | 107.9 | 73.5 | 784.8 | 749.6 | 4.5% |
| x86-64 | SHAKE-256s | 670.1 | 466.9 | 1408.7 | 1206.2 | 14.4% |
| x86-64 | SHAKE-256f | 33.2 | 23.7 | 131.5 | 122.0 | 7.2% |
| x86-64-v3 | SHAKE-128s | 92.4 | 55.4 | 741.0 | 703.7 | 5.0% |
| x86-64-v3 | SHAKE-256s | 582.5 | 402.5 | 1063.1 | 882.0 | 17.0% |
| x86-64-v3 | SHAKE-256f | 28.9 | 20.0 | 92.6 | 83.6 | 9.7% |

### Original experiment

The [paired observations](../../benchmarks/data/slh-fors-batching-2026-12-20.csv)
were recorded with the experiment at revision
`47786825d650cfcd914783f73e0094f428cc0a0d`, based on native source
revision `2c9f3e8`, using Rust 1.97.1 on x86_64-pc-windows-msvc on an
Intel Core i5-1340P. The samples use uncached signing.
Each backend used one generated key and three deterministic messages per
parameter set. The benchmark alternates the order of scalar and batched signing
and checks signature equality for every pair. Key generation is outside the
timed region. The FORS stage includes leaf and parent hashes and root compression.
The remaining signing time is mostly XMSS and its WOTS+ work. The table shows
median milliseconds per signature or stage. Divide 1,000 by the signing
column to obtain signatures per second.

| Build | Parameter set | Scalar FORS | Batched FORS | Scalar signing | Batched signing |
| --- | --- | ---: | ---: | ---: | ---: |
| SSE2 | SHAKE-128s | 55.7 | 46.3 | 728.9 | 720.7 |
| SSE2 | SHAKE-256s | 360.5 | 265.2 | 1177.0 | 976.6 |
| SSE2 | SHAKE-256f | 18.8 | 13.5 | 113.5 | 110.9 |
| AVX2 | SHAKE-128s | 64.6 | 44.5 | 723.8 | 721.8 |
| AVX2 | SHAKE-256s | 397.7 | 254.2 | 1176.4 | 1011.2 |
| AVX2 | SHAKE-256f | 19.2 | 12.8 | 123.6 | 119.6 |

AVX2 SHAKE-256s was about 14–16% faster end to end in the three pairs on
this machine. SHAKE-128s and SHAKE-256f were mixed at end-to-end level.
These earlier measurements used scalar WOTS+ chains.

The x64 unwind records and direct calls in the optimized test binaries give
the lower bounds below along the live signing → tree reduction → leaf batch →
short hash → permutation path. The sums include return addresses and saved
registers. They exclude caller storage, extra dynamic alignment and any higher
stack use on other paths. Whole-call peak stack needs a separate measurement.

| Build | SHAKE-128s | SHAKE-256s and SHAKE-256f |
| --- | ---: | ---: |
| SSE2 | 4,216 bytes | 4,552 bytes |
| AVX2 | 5,192 bytes | 5,560 bytes |

The agreement test covers the first and last leaves at multiple tree indices,
every residual group width, exact selected bytes, roots and authentication
paths, and complete deterministic and fixed-entropy signatures across all
three parameter sets. These are focused equivalence checks on the two test
builds. Runtime dispatch and compiler-level erasure of spills are outside
this experiment.
