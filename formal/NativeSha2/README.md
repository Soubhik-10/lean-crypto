# Native SHA-384 and SHA-512

Run `python3 -I scripts/check_native_sha2.py` from the repository root with
Python 3.11+ and the [pinned Lean toolchain](../lean-toolchain). The scheduled
and manual [formal workflow](../../.github/workflows/formal.yml) runs the same
check and uploads the generated source, input hashes, tool versions and
negative-control logs under `lean-library-evidence/native-sha2/`.

## Correspondence

The [checker](../../scripts/check_native_sha2.py) reads the production
[SHA-2 backend](../../crates/ecdsa/src/sha2.rs) and ECDSA callers with
`native-sha2` enabled. It checks the Cargo library path, feature declarations,
curve hash selection and scalar byte widths. It pins the normalized Rust
source files and checks the state and compression control flow against
the forms translated by hand in Lean. The generated `NativeSha2.Source` supplies the
curve-selected IVs, widths, round constants, rotations, schedule expression,
two temporary values, ordered working-register assignments and padding
parameters. A change to the Rust code requires reviewing the translation
before updating the pins. The independent [framing](../Adapters/Sha2.lean)
and [compression](../Adapters/Sha2Compression.lean) specifications supply
the reference equations.

- [Compression](Compression.lean) proves big-endian block loading and
  `UInt64` arithmetic modulo 2^64. Before each of 80 rounds the live
  words of the 16-slot ring agree with the full schedule. The updated
  registers and feed-forward agree for any chaining state and full block.
- [Streaming](Streaming.lean) models the live prefix of the Rust buffer.
  It proves the partial-copy and early-return branches, direct block loop,
  byte count and final padding. Tails below 112 bytes use one final block.
  Longer tails use two. For arbitrary updates totaling fewer than 2^128
  **bits**, `hash_eq` proves agreement with the one-shot reference.
- For P-384 and P-521, `message` and `prehash` cover the bytes and shift
  entering `digest_scalar`. Hashing once or supplying the corresponding
  exact-width prehash gives the same input with no truncation or right shift.
  This covers the public fixed-width functions. The general prehash traits
  can accept other lengths.
- [Hmac](Hmac.lean) uses the [ECDSA gate](../../scripts/check_ecdsa.py)
  to rebuild the Rust bindings for [the nonce model](../Ecdsa/Nonce.lean).
  Both digest aliases, the 128-byte block and the 48/64-byte outputs are
  checked. For any Rust message slice shorter than 2^64 bytes, the bit count
  fits and the digest satisfies the signing guard. Prehash slices go directly
  to scalar conversion. Only the scalar-width encoding reaches the DRBG.
  Thus at most 263 bytes follow the inner pad (V, tag, secret, scalar and
  entropy) and at most 64 follow the outer pad.
- For a valid private scalar and the same entropy result, `request_eq`
  and `message_eq` give identical RNG counts and outcomes on every finite
  prefix. The proofs compare both K and V, the split updates and the output
  bytes at each fill. P-521 retains the entire second V while copying just
  two bytes from it. Rejected candidates advance the state. Entropy failure
  and the empty and oversized prehash guards are included.

[The audit](Audit.lean) requires the named contracts and checks transitive
dependencies, allowing only `propext`, `Classical.choice` and `Quot.sound`.
Controls reject an injected assumption and a missing contract. Bypassing
the pins, the checker rejects a changed refill branch and a swapped hash
alias. Lean rejects a changed block size, constant, rotation, padding
threshold and output width. Two further controls mutate the native model
of external library calls, dropping a split update or truncating V.

## Trust boundary

The translation is specific to these pinned Rust forms. It trusts the
Python recognizer, the handwritten mapping of control flow to Lean, the
kernel, macro and trait dispatch, and Rust's wrapping arithmetic,
byte conversions, slices and iterators. No Rust compiler runs in the proof
step. Applying the result to an executable assumes correct compilation and
hardware execution. The Rust CI toolchain is 1.97.1. For separate runtime
evidence, run `cargo test --locked --release -p lean-ecdsa --features native-sha2`.

The [ECDSA assumptions](../Ecdsa/README.md) still apply. In particular,
the locked rfc6979, hmac and crypto-bigint implementations must realize
the modeled equations. The default sha2 implementation must realize the
reference digest. No random source, progress guarantee, curve arithmetic,
timing, side channels, zeroization or cryptographic security is verified
by this check. The entropy bytes and arithmetic callbacks are common
inputs to the two executions.
