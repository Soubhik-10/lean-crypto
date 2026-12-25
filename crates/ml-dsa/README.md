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

The in-tree FIPS 204 implementation handles ML-DSA-44 and ML-DSA-65.
[The Lean proof guide](../../formal/Dsa/README.md) describes the adapter contracts and their assumptions.

## Public matrix expansion

ML-DSA expands the public matrix with two independent SHAKE128 streams on
x86-64 targets with SSE2 and four streams in builds explicitly targeting
AVX2. The build target determines the required CPU features. Other targets
use the scalar SHAKE128 sampler. Key encoding and signing randomness are
independent of the choice of matrix sampler.

The table shows median paired latency reductions against the scalar sampler
at `2c9f3e8`. The release build used Rust 1.97.1 on an Intel Core i5-1340P
running x86-64 Windows. Each build ran three times with 33 paired batches
of 32 seeds per parameter set and alternated baseline and batched calls.
The AVX2 build set `-C target-feature=+avx2` for both sides. First
verification includes raw public-key import. The signing and verification
inputs were prepared outside each measured operation.

| Build | Parameter set | Matrix expansion | Key generation | Raw import | First verification |
| --- | --- | ---: | ---: | ---: | ---: |
| SSE2 | ML-DSA-44 | 27% | 11% | 21% | 11% |
| SSE2 | ML-DSA-65 | 26% | 11% | 21% | 12% |
| AVX2 | ML-DSA-44 | 56% | 26% | 44% | 28% |
| AVX2 | ML-DSA-65 | 53% | 25% | 44% | 30% |

In the measurement executable, the two SIMD sampler instances and their
shared permutation occupied 8,381 bytes of machine code with SSE2 and
8,051 bytes with AVX2, before linker folding or removal. The scalar
sampler and representative outlined matrix constructor occupied 1,871 and
1,967 bytes respectively, with another 1,466 bytes for the shared scalar
permutation. These are selected object-code sections. Other operations
still use the scalar permutation.

Summing optimized local stack allocations along the key-generation matrix
call path gave 57,848 to 57,432 bytes for ML-DSA-44 and 139,456 to 95,960
bytes for ML-DSA-65 with SSE2. In the explicit AVX2 build, the same estimate
changed from 57,912 to 58,856 bytes and from 139,520 to 97,480 bytes
respectively. The 944-byte increase is limited to ML-DSA-44 in that host
AVX2 build. These estimates exclude saved registers, return addresses and
the caller's stack.

## SHAKE256 challenge sampling

The one-byte reader remains in `Poly::challenge`. At `41533bc`, Rust 1.97.1
inlined the reads on Windows x64 and Cortex-M. Within a SHAKE block the
usual path loads one byte and advances the cursor. A 16-byte buffer made
sampling slower for both parameter sets. Signing moved in both directions
across runs. The small verification changes had opposite signs between
parameter sets and were within the variation between batches.

| Parameter set | Operation | One byte | Buffered | Paired change |
| --- | --- | ---: | ---: | ---: |
| ML-DSA-44 | Sample | 353 ns | 367 ns | +3.33% |
| ML-DSA-44 | Sign | 195.93 µs | 195.09 µs | −0.05% |
| ML-DSA-44 | Verify | 22.63 µs | 22.57 µs | −0.20% |
| ML-DSA-65 | Sample | 369 ns | 376 ns | +2.74% |
| ML-DSA-65 | Sign | 288.35 µs | 288.60 µs | +0.02% |
| ML-DSA-65 | Verify | 32.37 µs | 32.41 µs | +0.22% |

The candidate read the same eight little-endian sign bytes, then filled a
zeroizing buffer with `min(16, 256 - i)` bytes at a time, starting at
`i = 256 - tau`. Each byte above `i` was discarded. Only accepted bytes
advanced `i` and consumed a sign bit. Capping each read by the remaining
acceptances avoids reading past the final candidate, even after retries.

[Six local runs](../../benchmarks/data/ml-challenge-reads.csv) used an
Intel Core i5-1340P with single-CPU affinity, Windows x64, `rustc -O` and
the locked release dependencies. Each executable linked both versions,
swapping their crate names for alternate runs. Each operation alternated
which version ran first, with four warm-up pairs and 32 measured pairs.
Each column reports the median of the six run medians. Paired changes use
`100 × (buffered / one_byte − 1)` per pair before taking medians. To show the
spread, the CSV includes the 8th and 25th smallest changes in each run.

- Each sampling batch cycled 32 times through the 256 repeated-byte seeds
  of length 32 or 48. Both versions returned identical polynomials.
- Signing used the expanded key from `[42; 32]`, an empty context and
  messages `[i; 32]` for `i` from 0 through 31. Each batch signed all 32
  messages deterministically or verified them four times using a prepared
  key. Outside timing, deterministic and fixed-entropy (`[46; 32]`)
  signatures matched byte for byte. Both versions accepted those signatures
  and rejected a flipped first bit and a missing first byte.
- Synthetic streams for both weights accepted 0, 7 or 15 bytes before a
  run of `0xff` through candidate offset 16, 32, 64, 128 or 256. Both
  samplers agreed on all coefficients and the exact reader position.

With `cargo rustc -p lean-ml-dsa --release -- --emit=asm`, the sampler
frame including register pushes grew from 696 to 760 bytes on Windows x64
and from 672 to 680 bytes on `thumbv7em-none-eabi`. The linear stack
reservation stayed at 624 bytes on `wasm32-unknown-unknown`. These static
figures exclude callers and callees. Only the host was timed.
