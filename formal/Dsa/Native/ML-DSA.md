# ML-DSA native checks

Each selected variant checks the parameter initializer and the concrete
dimensions and gamma2 passed to Rust signing and verification. Lean checks
public-key and signature sizes and the rejection-bound product from FIPS 204.

The compiler-matched 32-bit word functions implement canonical reduction,
centering, modular addition and the bounded quotient and remainder for both
gamma2 values. The extracted 64-bit modular multiplication reduces the full
product of any two canonical residues. A separate 32-bit-target model proves reduction of the exact
46-bit product produced by the split multiplier.

The handwritten wire model proves packing and unpacking round trips for fixed
polynomials, accumulator bounds, response norm checks and canonical hints.
It treats the Rust iteration and slice behavior through their modeled loops.
## Family and native boundary

[The wrapper proofs](../MlWrapper.lean) check the following sizes and nonce
budgets against the extracted parameter sets.

| Variant | Seed suffix | Public key bytes | Signature bytes | Full attempts |
| --- | --- | --- | --- | --- |
| ML-DSA-44 | 4, 4 | 1312 | 2420 | 16384 |
| ML-DSA-65 | 6, 5 | 1952 | 3309 | 13107 |

For both rows the dev MIR check covers the seed XOF call, its 32/64/32
split and the ten-bit public-key packing and import callbacks. For any
canonical input polynomial Lean bounds the rounding intermediates and
proves that the modeled wire round trip preserves the scaled public row.
This does not establish that generation computes every input polynomial
correctly or that the native pack and unpack loops implement the wire model.

The matcher also checks message framing, the nonce range, stride and
exhaustion path, and the verification prefix through hint, length and
response norm checks. Malformed hints and out-of-range responses fail
independently of the final comparison, assuming the modeled low-bit decoder.
The attempt bound counts complete nonce vectors, without proving the retry
decisions. MIR mutations exercise the packing call, argument order, guard
conditions, randomizer, RNG failure and nonce stride independently of pins.

Sampling, full polynomial multiplication and NTT equivalence, SHAKE, the
signing body and the verification tail remain trusted for both variants.
The generated-key round trip is conditional on backend correctness. No
runtime vector or timing result is inferred from these proofs.
