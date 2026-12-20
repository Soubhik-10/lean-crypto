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
Full polynomial multiplication/NTT equivalence and the complete signing and
verification programs remain outside the proof.
