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

[Nonce](Nonce.lean) proves the following for each curve.

- An empty prehash fails before any RNG call. An RNG error stops signing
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

**Edge case.** The locked `rfc6979` implementation checks the bit count
in a `u32`. For the variable-length signing trait, a prehash of at least
2²⁹ bytes after a successful RNG call reaches its overflow panic. The model
records that outcome separately. This follows from source inspection.
The fixed-width and message routes fit the bound. Verification does not
call the generator.

The checker matches the Rust wrappers, digest loop and signing closure,
translates the generator arguments and checks the locked versions.
Rehashing a prehash, shifting the wrong number of bits or moving generator
creation into the closure fails recognition. Omitting entropy changes the
generated input and fails the Lean seed equation. Each mutation bypasses
the file hashes.

The external equations model `rfc6979` 0.6.0, `hmac` 0.13.0 and
`crypto-bigint` 0.7.12. Their Rust implementations, trait dispatch,
fixed-width conversions and RNG fill semantics are trusted. The digest
calls use the same incremental SHA-2 contract as the
[native proofs](../NativeSha2/README.md), with fewer than 2¹²⁸ input bits.
The external `sha2` 0.11.3 backend is assumed to implement that contract.
The signing equations assume correct affine coordinates, Montgomery
arithmetic and inverses. No randomness quality or security claim follows.

## P-384

The [curve module](P384.lean) checks six limbs, 48-byte scalars, both
SHA-384 selections, 49/97-byte SEC1, 96-byte raw signatures, the 384-bit
nonce container, generator membership and the two actual Montgomery low
inverses. The digest needs at most one subtraction. The projective test
has two possible x coordinates below the field prime. Its proof assumes
cancellation of nonzero Z squared.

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
For a nonzero canonical root, negation selects the other parity. The inverse
identity assumes Fermat's equation for the input.

[Window](Window.lean) proves the public double-scalar schedule, including
the two pending indices, odd-digit selection, every table bound and the
single doubling per bit. The invariant accounts for a selected window
until its low bit is reached. The result is specialized to both reduced
P-521 scalars. The table contract assumes correct point doubling and
addition of the selected odd multiples. The checker matches the Rust
loop and extracts its operand order. Controls change that order, the
P-521 mask and the cross-limb shift.

## Wire acceptance

[Sec1](Sec1.lean) characterizes accepted packets as the compressed or
uncompressed encoding of a finite point with canonical coordinates satisfying
the curve equation. It checks the supplied square root before choosing its
parity, including the case where the root is zero. Both curve instantiations
use the actual field prime, coefficient and width. `PrimeFacts` states two
field assumptions explicitly. Fermat's identity holds for canonical residues,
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
| Arithmetic | Carry, borrow, multiply-accumulate bounds, diagonal and doubled cross terms, final high-word selection, [Montgomery cancellation and conversions](Montgomery.lean), product and exponent folding. | The accumulator models whole integers. Array indexing, exact correspondence of each limb loop and the public inversion digits remain obligations. The inverse theorem requires the nonzero input's Fermat identity. |
| Points | [Fixed-base comb, odd-window lookup and exceptional cases](Point.lean), reduction of the signature coordinate, and a generated-key signing round trip under the stated hypotheses. | Correct table multiples, bit extraction, field arithmetic and scalar inverses remain assumptions. The algebraic verdict uses the generated public key and a successful nonzero signature. |

[Jacobian](Jacobian.lean) checks the straight-line Rust coordinate operations
for both curves. The checker translates each add, subtract, multiply and square
in `double` and `add_distinct` to Lean. For arbitrary projective scales, the
output satisfies the affine group formulas under the tangent or chord slope
relation. The calculation includes zero-scale doubling, zero y, equality
flags, affine recovery and cancellation of Z squared given inverses. These
algebraic identities assume the field representation implements the ring
operations. The proofs do not establish prime-field construction, inversion
for every nonzero input or the Rust limb loops.

Controls bypass the outer pins and alter a generator coordinate, drop the
carry propagation word, duplicate a DER component, change the signing call
or replace eight times beta with six times beta in the doubling calculation.
The checker also requires
rejection of an undeclared assumption and a missing theorem. The result does
not establish full Rust refinement, compiler behavior, constant time, memory
safety or secret erasure.
