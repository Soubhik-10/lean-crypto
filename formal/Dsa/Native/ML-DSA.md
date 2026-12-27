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
[The transform proofs](MlTransform.lean) derive the K canonical rows
needed by `prepared_public` from the matrix, transformed s1, row product,
inverse transform and addition of s2. The two `prepared` theorems check
the declared byte width, the concrete NTT of the scaled Power2Round
coefficients, and exact reimport of the matrix, transformed rows and digest.

The trusted source matcher checks the Rust butterflies, twiddle table,
fused inverse scaling and pointwise loops. It emits both layer schedules.
Lean relates each layer to FIPS 204 Algorithms 41 and 42 over residues
modulo 8,380,417. It checks the bit-reversed powers of 1753, index bounds,
64-bit reciprocal arithmetic, both narrow multipliers and the modular
inverse of 256. The daily audit rejects changes to either twiddle index,
either final scale or row accumulation independently of file pins.

The key construction takes deterministic SHAKE and sampling functions.
Matrix entries are canonical NTT-domain polynomials and eta samples are
canonical coefficient-domain polynomials at the specified nonces. FIPS
key generation requires those functions to implement the standard
expansions. The proofs assume normal Rust slice, iterator, array and
bit-reversal semantics. The identity relating transformed products to
negacyclic convolution remains a separate premise for signing and verification.

The matcher also checks message framing, the nonce range, stride and
exhaustion path, and the verification prefix through hint, length and
response norm checks. The grouped decoder feeds the response subtraction.
For every exact-width signature, `admissible_iff` equates the native
checks with ordered, zero-padded hint rows and pointwise bounds on the
mathematical response digits. This claim is independent of the digest and
final comparison.

## Signing loop

[The signing model](../MlSigning.lean) uses the prepared public-key digest,
framed message and 32-byte randomizer to derive the mask seed. Each attempt
uses `i * L + j` for column `j`. The last complete vectors end at nonce 65,535
and 65,534 respectively. The model accumulates the matrix product in column
order, packs the high parts, hashes them after the message representative
and uses the sampled challenge to compute the response, low parts and hints.

The trusted dev MIR matcher checks the relevant operations, closure calls,
comparisons, retry edges and output uses. It follows normal edges from entry
with the final acceptance edge removed. Only the output splits and their
projections may access the caller buffer on these paths. The release MIR
trace proof still checks all normal paths through a returned error. Mutation
controls independently change each rejection comparison, an early write,
mask input order, the sampling nonce and a cumulative hint count.

`tests` proves that the accumulated flags reject each norm at or above its
bound and allow a weight equal to the capacity. `first`, `last` and
`exhaustion` relate the loop to the least admissible index, including the
final attempt and the unchanged caller buffer on failure. `writer` proves
the response packing, total length and canonical hint parsing. `contract`
derives `SignContract` for both modes with a backend defined by that
independent search and mathematical digit encoding.

The proof assumes deterministic SHAKE, sampling and polynomial operations,
including NTT arithmetic, centering, decomposition with width-bounded high
parts, and the absence of signed overflow for canonical inputs. It assumes
the prepared key supplies the corresponding matrix and public-key digest.
The byte codec here models signing output only. Verification, equivalence
to a separate backend and the generated-key round trip retain their own
hypotheses. No timing or machine-code claim follows.

## Arbitrary-input verification

[The verifier proofs](MlVerdict.lean) derive `VerifyContract` with the native
canonical decoder. `verdict44` and `verdict65` cover all contexts, messages
and signature byte strings under a valid prepared key. The decision requires
a valid length and canonical encoding, then compares the complete 32- or
48-byte challenge with the hash of the representative and ordered high rows.
The source matcher checks the verifier tail and decomposition against the
reviewed Rust bodies. It rejects reversed correction, a missing final byte,
addition of the public term or substitution of a digest input independently
of the file pins.

The mathematical product is negacyclic modulo 8,380,417 at degree 256.
`Transform` requires inverse cancellation, preservation of zero, addition
and subtraction, and pointwise multiplication of transforms implementing
that product. The prepared key supplies the NTT-domain matrix corresponding
to `matrix`, transformed scaled public rows corresponding to `t1`, and the
64-byte public-key hash. `challenge` models SampleInBall for the selected
tau. `shake` must model SHAKE256 on the concatenated input with the specified
output length. The proof uses the same deterministic functions on both
sides. It assumes normal-return iterator and slice semantics and canonical
coefficient arithmetic. It proves the decomposition, hint direction and
wraparound with the checked reciprocal division for both gamma2 values.

The separate `roundtrip` assumes the public-key rounding equation and the
signer's successful response, commitment, hint equations and coefficient
bounds. It uses distributivity, zero multiplication and commuting products
to reconstruct the signed commitment. These hypotheses are independent of
the arbitrary-input verdict. No timing or machine-code result is inferred.
