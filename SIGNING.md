# Signing safeguards

Callers protect and erase their seed storage and any raw secret keys they
export. Keep secret inputs, rejected candidates and intermediate values out
of logs, public caches and `Debug`. Optimizations that branch or index on
public verification inputs need a separate review before use in signing.

* **[ECDSA](crates/ecdsa/src/api.rs)** uses an infallible RNG for key
  generation. It clears the sampled bytes before accepting or retrying.
  The key owns a scalar cleared on drop and a public verifying key. Both
  key generation and signing [scan all seven public generator entries](crates/ecdsa/src/point.rs)
  with masked selection even for digit zero. They clear selected points and
  the working scalar. Only verification uses `mul_add_public`. Hedged signing
  guards the private key copy, entropy and nonce bytes with `Zeroizing`.
  Signing rejects empty prehashes and prehashes of 2²⁹ bytes or more before
  reading entropy. A partial RNG failure returns an error without a signature.
* **[ML-DSA](crates/ml-dsa/src/native/algorithm.rs)** borrows a seed during
  expansion. The signing key guards `K`, `s1`, `s2` and `t0`. The matrix,
  `t1`, encoded public key and its hash are public. Each attempt checks the
  entire response and low-bit vectors before deciding to retry. It then
  checks the full correction vector and hint weight before encoding any
  output. Trial challenges, polynomial buffers, products and hints use
  drop guards, including on retry. The mask seed stays guarded across
  attempts and is cleared on return.
* **[SLH-DSA](crates/slh-dsa/src/lib.rs)** owns and clears the secret seed
  and PRF key alongside the public seed and root. A prepared signer borrows
  that key and a caller buffer of public top XMSS nodes after a root check.
  Signing entropy and batched FORS and WOTS secret values use `Zeroizing`.
  The [packed hash path](crates/slh-dsa/src/algorithm/hash.rs) also clears
  lane state. Scalar chains overwrite their running value.
* **[leanSPHINCS](crates/sphincs/src/signing.rs)** borrows the secret seed.
  The reusable cache holds the public key and top tree. Signing derives the
  PRF key on demand. Count every 160-v1 signing request, including retries
  and failures, against the seed's `SIGNATURE_LIMIT` across devices.
  Bounded searches return a complete signature or
  `RandomizerExhausted` or `CounterExhausted { layer }`. Tests exercise a
  zero randomizer budget and bounded WOTS counters.

## Checks and limits

The [buffer tests](crates/crypto/tests/dsa_signing_buffers.rs) compare
deterministic signing with fixed nonzero entropy for all five ML-DSA and
SLH-DSA parameter sets. Invalid sizes and 256-byte contexts fail before RNG
consumption. Errors, including a partial RNG fill, leave the destination
unchanged. Release CI also forces ML-DSA-44 to reject all 16,384 attempts
using a test-only zero response bound and checks the destination.

The [native ML-DSA proof](formal/Dsa/Native/MlLink.lean) checks that every
normal error return from `Secret::sign` preserves the caller's bytes. Run
`python3 scripts/check_dsa.py` with Rust 1.97.1 and the pinned Lean toolchain.
The [MIR checker](scripts/dsa_native_mir.py) pins the release basic blocks
and tracks the original slice and the results of all three splits. A use of
any output part may change the entire buffer. Lean checks that such a use
cannot reach either error assignment and that neither error path can use
the output before returning. This covers arbitrary retries, including
exhaustion. It assumes correct MIR lowering, exclusive access and ordinary
slice semantics. The reviewed default builds are x86-64 Linux and Windows.
Unwinding, successful signature contents and the rejection arithmetic are
outside this contract.

Windows x64 release checks used Rust 1.97.1 and the same public fixtures.
The portable run followed the [scalar procedure](benchmarks/evm2/dsa/SIGNING_STACK.md)
in temporary ML-DSA, SLH-DSA and leanSPHINCS sources. The unmodified x64
builds used baseline SSE2 and AVX2. The latter enabled `shared-shake`,
ECDSA `native-sha2` and leanSPHINCS `fast-keccak,asm-keccak`.
Both x64 builds passed the ECDSA and leanSPHINCS allocation tests. A
separate run with the ECDSA counting allocator around the 33 calls in the
[signing probe](benchmarks/evm2/dsa/signing_stack.rs) counted zero
allocations or reallocations in each build.

| Signing into a caller buffer | SSE2 bytes | AVX2 with shared SHAKE bytes |
| --- | ---: | ---: |
| ML-DSA-44 | 19,168 | 20,208 |
| ML-DSA-65 | 24,304 | 25,296 |
| SLH-DSA SHAKE-128s | 5,088 | 5,872 |
| SLH-DSA SHAKE-256s and SHAKE-256f | 5,424 | 6,128 |

These are observed stack peaks using the linked probe with nightly
`f7575a9da` and `-Zinstrument-mcount`. Key setup, cache and destination
storage are excluded. Prepared SLH-DSA had the same peaks. These test and
CI changes leave production code unchanged. Measurements depend on the
build and inputs and give no worst-case bound.

[Functional proofs](formal/README.md) cover the stated models and source
checks. Neither proofs nor fixtures establish constant-time execution,
hardware leakage resistance or complete erasure of temporaries, including
leanSPHINCS scratch, compiler copies, spills and registers.
