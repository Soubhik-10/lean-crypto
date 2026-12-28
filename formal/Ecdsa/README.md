# ECDSA source contracts

Run `python3 scripts/check_ecdsa.py` with Python 3.11+ and the toolchain named in
[lean-toolchain](../lean-toolchain). The scheduled formal job retains the
generated Lean input, evidence manifest and rejection logs from
`formal/.cache/library-evidence/ecdsa-*/`. The [audit](Audit.lean) requires
each listed theorem and checks transitive assumptions.

## Prehashes and hedged signing

[Prehash](Prehash.lean) connects both digest routes to the
[SHA-2 reference](../Adapters/Sha2.lean) and the big-endian codec. A
message is hashed once. A supplied digest reaches signing and verification
unchanged. The 48- and 64-byte fixed inputs need no shift. For arbitrary
lengths, discarding whole trailing octets and then excess bits agrees
with the Rust prefix and limb loop. P-521 shifts by seven exactly when
at least 66 bytes were supplied. One conditional subtraction gives the
residue modulo the curve order.

[Conversion](Conversion.lean) proves that the reversed byte loops read
and write the big-endian value, including leading zeroes. The proof uses
the indexed limb buffer. Each byte update touches one in-bounds limb and
adds disjoint bits. The equality and comparison loops give the scalar
range predicate. Both overflowing subtraction flags together give the
indexed borrow, and per-word selection returns the original input on
underflow. Both the prehash and signing coordinate reductions use this
result. The checker rejects a reversed index, wrong write shift, lost
top limb, exchanged selector inputs or missing borrow even if the
source pins are refreshed.

[Nonce](Nonce.lean) proves the following for each curve.

- The signing trait rejects empty prehashes and lengths of at least 2²⁹ bytes
  before any RNG call. For supported lengths an RNG error stops signing
  after one attempted fill. On success the generator receives the fixed-width
  private scalar, original digest, one 48- or 66-byte entropy draw and
  the order decoded from its 48- or 72-byte container.
- HMAC key normalization and pad reuse agree with the inner and outer
  SHA-2 hashes. The generator applies both tagged initialization rounds
  to the private bytes, fixed-width reduced digest and entropy, in order.
  P-384 uses one output block. P-521 takes 64 bytes and two more from the
  next block. The full last chaining value participates in the update.
- An out-of-range candidate advances the generator without a signing
  attempt. Zero `r` or `s` retries with the advanced state. Failed
  `affine_x` conversion returns an error. The finite trace counts DRBG
  fills. A return persists for every extension of that trace. Termination
  requires a finite prefix that returns.

The locked `rfc6979` implementation stores the digest bit count in a `u32`.
The signing wrapper calls `valid_prehash_len` to check the byte length against
`u32::MAX / 8` before requesting entropy. `Nonce.guards` checks the error and draw count.
The fixed-width and message routes always supply a supported digest.
Verification does not call the generator.

The checker matches the Rust wrappers, digest loop and signing closure,
translates the generator arguments and checks the locked versions.
Removing the length bound, drawing entropy before validation, rehashing a
prehash, shifting the wrong number of bits or moving generator creation into
the closure fails recognition. Omitting entropy changes the
generated input and fails the Lean seed equation. Each mutation bypasses
the file hashes.

The external equations model `rfc6979` 0.6.0, `hmac` 0.13.0 and
`crypto-bigint` 0.7.12. Their Rust implementations, trait dispatch,
external integer conversions and RNG fill semantics are trusted. The digest
calls use the same incremental SHA-2 contract as the
[native proofs](../NativeSha2/README.md), with fewer than 2¹²⁸ input bits.
The external `sha2` 0.11.3 backend is assumed to implement that contract.
The signing equations assume correct affine coordinates, Montgomery
arithmetic and inverses. No randomness quality or security claim follows.

## Key construction and public signing

[Signing](Signing.lean) relates the masked first byte of each full-width
draw to reduction modulo the curve bit width. Key generation needs a
finite prefix with an accepted scalar. Imported keys have exactly the
exported bytes of a valid scalar. The generator's exact order excludes
infinity for every accepted scalar, and the affine projection and SEC1
checks give the corresponding uncompressed public key.

A successful nonce trace gives a pair of nonzero in-range components.
The proof decodes both fixed-width fields in order, applies the
double-scalar law and uses `signature_x` to check both scaled candidates
under cancellation by nonzero Z squared. The result covers
a message and the same digest supplied to prehash signing with identical
entropy. The [facade proof](../Facade/Signing.lean) instantiates the
backend premise for both curves. A failed borrow leaves the RNG alone.
After a successful signature the next call receives the updated RNG state.
The facade uses an infallible RNG. Entropy errors belong to the separate
fallible signing trait. A prefix without a signature makes no claim of
termination.

## Encoded verification and round trips

[Interpretation](Interpretation.lean) constructs `Signing.Ops` and
`Tables.Projective` from one `Public.Curve` per profile. The group,
generator coordinates, order and affine coordinates are shared. Each finite
point may use any nonzero canonical Z. The proof recovers both coordinates
after scaling by Z² and Z³. Scalar inverses and the P-384 field inverse use
the indexed Montgomery power and conversion by one. The P-521 field
inverse uses the separate field table and fold. The checked generator comb
agrees with scalar multiplication after reduction by the generator order.
The same indexed Montgomery multiplication, addition and conversion rules
derive the signing step and the two verification scalars. The trace theorem
relates those steps to the hedged nonce model for every finite prefix.

[Public](Public.lean) proves `p384_verdict` and `p521_verdict` for arbitrary
key and signature bytes. Verification succeeds exactly for an encoded
finite point, canonical in-range components and a finite affine sum whose
x coordinate reduces to r. The verifier uses the checked public window
schedule and both projective candidates. Malformed SEC1, raw or DER inputs
and infinity cannot satisfy this predicate. The Rust byte-slice functions
use raw signatures. The DER case first imports a signature with
`Signature::from_der`. The input is either a message or an exact-width
digest. `Curve.prehash_eq` relates them when the digest is the message hash.

The [trait results](Public.lean) extend the verdict to arbitrary prehash
slices. `Trait.verdict` rejects empty input and otherwise uses the truncated,
reduced scalar without a signing length limit. `Trait.fixed_eq` recovers
the exact-width verifier. `Trait.sign_eq` and `Trait.guards` relate the
indexed signing step and the RNG call count to the nonce trace.
`Trait.accepted` proves that a successful finite trace produces a signature
accepted on the identical prehash, with either SEC1 encoding and raw or
DER signature transport. The interoperability test covers one byte,
47–49 bytes on P-384, 63–67 on P-521 and 96 on each curve.

`p384_roundtrip` and `p521_roundtrip` require two progress witnesses, an
accepted key draw and a successful finite nonce trace. They derive the
serialized signature and its acceptance with either SEC1 encoding and
either signature encoding. The facade checks arbitrary raw message
verdicts and successful calls with its own RNG and borrowing behavior.

The remaining inputs are primality of the field and order, the group and
affine laws, exact generator order, canonical point
encoding and the scale bounds. The separate `Curve.both_representatives`
result proves equal verdicts for s and n − s under two additional group
facts. Multiplication by n sends every point to infinity, and inverse
finite points share an x coordinate. The ASN.1 reader, external nonce and
hash contracts, caller randomness, decoded field operations, Rust lowering
and compiler remain trusted. Controls bypass the pins to test rehashing a
supplied digest, dropping a subtraction borrow and accepting failed signature
or key imports. The signing proof derives the one-subtraction bound from
the affine x coordinate. The Rust lowering still assumes the semantics of
unsigned overflow, casts, slices, iteration and the single-word equality
and selection operations in `subtle`.

## P-384

The [curve module](P384.lean) checks six limbs, 48-byte scalars, both
SHA-384 selections, 49/97-byte SEC1, 96-byte raw signatures, the 384-bit
nonce container, generator membership and the two actual Montgomery low
inverses. The digest needs at most one subtraction. The projective test
has two possible x coordinates below the field prime.

### Indexed arithmetic

[Indexed](Indexed.lean) represents a buffer by its little-endian base-2⁶⁴
digits. A write retains the prefix and suffix around its index. The
multiply-accumulate invariant tracks the weighted carry at every inner
loop boundary. The next row writes its carry into a fresh limb. For the
specialized square, the partial sum of doubled cross terms, diagonal and
unprocessed suffix square stays equal to the original square. The proof
covers the bit carried between doubled words and both adjacent diagonal
stores. [Reduction](Reduction.lean) propagates the carry from `i + N`
through `2 * N` inclusive. The buffer bound forces the carry out of that
last word to vanish. The final selection uses that high word as well as
the borrow, including when the lower N words alone are below the modulus.

[P384Arithmetic](P384Arithmetic.lean) instantiates the results for the
field and scalar order. The conversion proof includes the repeated
doublings that form R². [Power](Power.lean) reconstructs each window of
up to eight bits across limb boundaries and the full high-to-low nibble
schedule. Both P-384 inversion exponents are strictly between 2³⁸³ and
2³⁸⁴. Their first table lookup uses digit 95 counting from zero at the
low end. The remaining 95 digits are consumed with four squares per step.

Inversion depends on `Indexed.Prime m` for the chosen modulus. This says
`m > 1` and every positive integer below it is coprime to it. Those two
primality claims for the field and order are external. Lean derives
Fermat’s identity by permuting the nonzero residues and cancelling their
product. Callers supply a nonzero reduced value, without an exponentiation
hypothesis about that value.

The [loop checker](../../scripts/ecdsa_limbs.py) recognizes the reviewed
arithmetic bodies. Moving the first carry destination fails the loop check.
Changing the subtracted inversion digit changes the generated Lean input
and fails the exponent proof. Both controls bypass the file pins.
The model trusts the mapping of Rust limb reads, casts, shifts, leading-zero
and population counts, conditional selection and iteration to these digit
operations. The proofs do not model compilation or memory layout.

## P-521

The [curve module](P521.lean) checks nine limbs, 66-byte scalars, both
SHA-512 selections, 67/133-byte SEC1, 132-byte raw signatures and the
576-bit nonce container. The 64-byte digest is below the scalar order.
Leading zeros are preserved at the wire width. Values at or above 2^521
fail both field and scalar bounds.

The field uses the 521-bit split, while scalar multiplication uses the
nine-limb Montgomery reducer. For reduced inputs, the two halves of the
product add to less than twice the field prime. One subtraction gives the
canonical residue. The proofs cover the nine-bit mask, cross-limb shifts,
squaring and the repeated-square exponent for the square-root candidate.
For a nonzero canonical root, negation selects the other parity. Both inverse
proofs use the modulus-level primality dependency described above.

[P521Arithmetic](P521Arithmetic.lean) takes the actual nine-limb product
and square buffers from [Indexed](Indexed.lean). It proves the low mask
retains exactly 521 bits. Each high word joins bits from adjacent limbs
with shifts of nine and 55, giving the corresponding digit of the product
divided by 2⁵²¹. The folded result is canonical and the high limb contains
at most nine bits. The field conversion handles any nine-limb input.

The scalar order selects Montgomery reduction, including the extra high
word, and uses the ordinary multiplication loop for squares. The two
inversion exponents have highest bit 520. Both schedules start at nibble
130 and reconstruct the modulus minus two. Field powers use canonical
products and repeated squaring, while scalar powers use the shared
Montgomery proof. The checker recognizes both constructors and translates
the reducer condition. Reversing it or changing a cross-word shift
fails the Lean audit independently of the outer file hashes.

## Point tables and verification

[PointCurves](PointCurves.lean) instantiates both curves independently.
The [source checker](../../scripts/ecdsa_points.py) reads all seven pairs
in order. It supplies two chains of tangent witnesses and four chord
slopes computed from the generator alone. [CombTable](CombTable.lean)
checks every equation, coordinate bound, chain length and endpoint in
Lean. This gives the three columns and their four sums. Starting from
infinity, the scanned table selects the corresponding multiple for
each digit, including zero. [Point](Point.lean) assembles the rows.

[Tables](Tables.lean) relates the indexed shifts, masks and cross-limb
reads to bit slices. It derives the eight odd multiples for each public
table by successive addition of twice the input. The two addition paths
cover infinity, equality and opposite points. [Window](Window.lean)
tracks the pending index for each scalar until its low bit, including
partial windows. The resulting sum holds for arbitrary group inputs.

[Verdict](Verdict.lean) cancels Z squared using an inverse, rejects
infinity, and checks the carry and field bound before comparing r + n.
For any validated key and in-range signature, the returned boolean is
true exactly when the affine sum is finite with x mod n equal to r.
The affine predicate quantifies over the scalar inverse. It makes no
assumption about key generation or how the signature was produced.

The standalone point theorem starts at the scalar returned by
`digest_scalar` and requires scalar inversion on nonzero in-range values.
The public theorem supplies this scalar and the inversion proof from
the same profile used for signing. Rust recognition and lowering
of array operations, integer loops and conditional assignments are trusted.
Swapping complete comb entries or skipping the second representative
changes the generated Lean input and fails the proof even with refreshed
file pins.

### Live Jacobian coordinates

[Live](Live.lean) evaluates one translation of the Rust doubling and
distinct-addition expressions with both indexed operations and field
operations. `Rep` relates the three stored integers to an affine point at
any nonzero scale or to the all-zero identity. P-384 stores Montgomery
coordinates. P-521 stores canonical residues. The conversion proofs check
the constant-table shift separately from runtime imports.

[LiveTables](LiveTables.lean) derives the representation of all seven
entries from the coordinate certificate, handles the zero digit, and
tracks the accumulator through comb rows, odd multiples and both pending
windows. The two profile theorems compare live X and Z against both
signature candidates, prove the public verdict on arbitrary bytes and
use the live nonce multiplication and public key in the successful trace.
They require no scale or representation witnesses for intermediate states.

`Live.Laws` assumes the affine tangent and chord laws and that doubling
a point at y = 0 gives infinity. The underlying group, primality, external
encoding, hash and nonce assumptions remain those of `Public.Curve` and
the public theorems above. The proof uses source recognition and assumes
the compiler, limb and conditional word semantics. It concerns functional
correctness, including zero tests, without a machine-level timing claim.

## Wire acceptance

[Sec1](Sec1.lean) characterizes accepted packets as the compressed or
uncompressed encoding of a finite point with canonical coordinates satisfying
the curve equation. It checks the supplied square root before choosing its
parity, including the case where the root is zero. Both curve instantiations
use the actual field prime, coefficient and width. `Public.primeFacts`
derives the two `PrimeFacts` laws used for SEC1 decompression from the
same primality premise used for inversion. Fermat's identity holds for canonical residues,
and residues with equal squares are equal or opposites. The exponent and
parity proofs derive the result under those assumptions. `P521.unused_bits`
relates a forbidden high bit in the first byte to both range checks.

[Common](Common.lean) uses the [shared byte codec](../LeanCrypto/BigEndian.lean)
for the raw parser and both right-aligned DER copies. [Der](Der.lean) proves
that accepted packets are exactly the canonical encodings of valid raw
signatures. Restoring a fixed-width signature preserves every leading zero.
Both valid s representatives pass the same parsing checks.

The external `der` library (locked at 0.8.3) is modeled at the slice boundary.

- `Reader` requires a fully consumed SEQUENCE containing exactly two INTEGERs.
  For returned magnitudes of at most 66 bytes it specifies the minimal length
  encodings and the decoder's sign-octet rules, including rejection of negative
  and redundant encodings. Wider magnitudes fail the Rust length checks.
- `Writer` specifies the library's canonical encoding for two bounded nonzero
  components in order. The size proof covers a possible sign octet for each
  component, short or long sequence length and the 141-byte destination.

The source checker matches the Rust calls through both SEC1 branches, affine
validation, decompression, DER sequence and integer operations and final
consumption. Removing `reader.finish()` fails the wrapper check. Reversing
the parity choice changes the generated Lean input and fails the kernel
check. Both controls run independently of the outer file hashes.

## Boundaries

| Layer | Checked | Remaining assumptions |
| --- | --- | --- |
| Source | The [checker](../../scripts/check_ecdsa.py) pins the Rust API, point and arithmetic files, curve definition and constants. It reads the macro call, hash selections, widths, domain parameters, wrapper routes and high carry boundary. | The specialized recognizer, macro expansion, integer operations, loop lowering and library calls are trusted. Unrecognized file changes stop the run. |
| Wrappers | Count one message hash on signing and on verification after successful parsing. Prehash calls use zero message hashes. Malformed public inputs fail before hashing. Model caller draws, scalar rejection, entropy failure, affine errors, nonce retries and both s ranges. | External library correspondence, RNG quality and progress are inputs. Counts exclude the nonce generator's internal hashes. No termination claim for unbounded rejection sampling. |
| Wire | Both curves have byte-level acceptance and round-trip contracts for public keys and signatures. | The checker trusts Rust slice, integer and field operations, including Montgomery representation, exponentiation and the low-bit operation. The external ASN.1 and field assumptions are above. |
| Arithmetic | Carry, borrow, multiply-accumulate bounds, diagonal and doubled cross terms, final high-word selection, [Montgomery cancellation and conversions](Montgomery.lean), product and exponent folding. | Both curves use the indexed model with external primality and Rust operation assumptions described above. |
| Points | Concrete comb tables, public windows, projective rejection and affine verification for both curves. | Group, representation and arithmetic assumptions are detailed above. |

[Jacobian](Jacobian.lean) checks the straight-line Rust coordinate operations
for both curves. The checker translates each add, subtract, multiply and square
in `double` and `add_distinct` to Lean. For arbitrary projective scales, the
output satisfies the affine group formulas under the tangent or chord slope
relation. The calculation includes zero-scale doubling, zero y, equality
flags, affine recovery and cancellation of Z squared given inverses.
[Live](Live.lean) proves that the indexed operations implement those ring
operations. The proof assumes primality and does not cover the full
Rust implementation.

Controls bypass the outer pins and swap table entries, alter the Z update,
change the exceptional selector, alter a generator coordinate, drop the
carry propagation word, duplicate a DER component, change the signing call
or replace eight times beta with six times beta in the doubling calculation.
The checker also requires rejection of an undeclared assumption and a
missing theorem. The result does
not establish full Rust refinement, compiler behavior, constant time, memory
safety or secret erasure.
