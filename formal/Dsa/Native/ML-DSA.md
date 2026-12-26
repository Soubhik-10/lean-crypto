# ML-DSA native checks

Each selected variant checks the parameter initializer and the concrete
dimensions and gamma2 passed to Rust signing and verification. Lean checks
public-key and signature sizes and the rejection-bound product from FIPS 204.

The compiler-matched 32-bit word functions implement canonical reduction,
centering, modular addition and the bounded quotient and remainder for both
gamma2 values. The extracted 64-bit modular multiplication reduces the full
product of any two canonical residues. A separate 32-bit-target model proves reduction of the exact
46-bit product produced by the split multiplier.

[The grouped codec proofs](../MlPacking.lean) use the little-endian digit
definitions from [the wire model](MlWire.lean). The earlier 32-bit streaming
loops remain independent models. The Rust implementation uses 128-bit groups.

The [trusted MIR matcher](../../../scripts/dsa_ml_wrapper.py) checks both
dispatch switches, chunk and coefficient loops, callback indices, shifts,
masks, casts and little-endian copies. Lean checks that the extracted groups
tile a polynomial, call coefficients 0 through 255 in order, and refine
packing and unpacking for widths 4, 6, 10, 18 and 20. Packing requires
width-bounded callback results. Decoding covers every byte string of the
selected width. Standard-library iterator, slice and endian conversion
semantics are trusted.

## Family and native boundary

[The wrapper proofs](../MlWrapper.lean) check the following sizes and nonce
budgets against the extracted parameter sets.

| Variant | Seed suffix | Public key bytes | Signature bytes | Full attempts |
| --- | --- | --- | --- | --- |
| ML-DSA-44 | 4, 4 | 1312 | 2420 | 16384 |
| ML-DSA-65 | 6, 5 | 1952 | 3309 | 13107 |

For both variants the dev MIR check covers key construction and import,
including the 32/64/32 seed split, sampling calls, public row loop, NTT calls
and the digest input. Lean checks the signed 32-bit rounding arithmetic.
Given K canonical 256-coefficient rows after the row products, inverse NTT
and addition of s2, `prepared_public` proves that the emitted key has the
declared byte width and reimport reproduces the matrix, transformed public
rows and digest. This equality holds for arbitrary deterministic matrix,
NTT and XOF functions. Generation of those intermediate rows remains a
separate assumption.

The matcher also checks message framing, the nonce range, stride and
exhaustion path, and the verification prefix through hint, length and
response norm checks. The grouped decoder feeds the response subtraction.
For every exact-width signature, `admissible_iff` equates the native
checks with ordered, zero-padded hint rows and pointwise bounds on the
mathematical response digits. This claim is independent of the digest and
final comparison.

The attempt bound counts complete nonce vectors, without proving the retry
decisions. MIR mutations exercise group sizes, byte order, mask and
callback operations, key fields, argument order, guard conditions,
randomizer, RNG failure and nonce stride independently of pins.

Sampling, full polynomial multiplication and NTT equivalence, SHAKE, the
signing body and the verification tail remain trusted for both variants.
The generated-key round trip is conditional on backend correctness. No
runtime vector or timing result is inferred from these proofs.
