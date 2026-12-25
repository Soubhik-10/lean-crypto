# ECDSA source contracts

Run `python3 scripts/check_ecdsa.py` with the toolchain named in
[lean-toolchain](../lean-toolchain). The scheduled formal job retains the
generated Lean input, evidence manifest and rejection logs from
`formal/.cache/library-evidence/ecdsa-*/`. The [audit](Audit.lean) requires
each listed theorem and checks transitive assumptions.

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
For a nonzero canonical root, negation selects the other parity. Correct
decompression still requires the square and parity checks. The inverse
identity assumes Fermat's equation for the input.

[Window](Window.lean) proves the public double-scalar schedule, including
the two pending indices, odd-digit selection, every table bound and the
single doubling per bit. The invariant accounts for a selected window
until its low bit is reached. The result is specialized to both reduced
P-521 scalars. The table contract assumes correct point doubling and
addition of the selected odd multiples. The checker matches the Rust
loop and extracts its operand order. Controls change that order, the
P-521 mask and the cross-limb shift.

## Boundaries

| Layer | Checked | Remaining assumptions |
| --- | --- | --- |
| Source | The [checker](../../scripts/check_ecdsa.py) pins the Rust API, point and arithmetic files, curve definition and constants. It reads the macro call, hash selections, widths, domain parameters, wrapper routes and high carry boundary. | The specialized recognizer, macro expansion, integer operations, loop lowering and library calls are trusted. Unrecognized file changes stop the run. |
| Wrappers | Count one message hash on signing and on verification after successful parsing. Prehash calls use zero message hashes. Malformed public inputs fail before hashing. Model caller draws, scalar rejection, entropy failure, affine errors, nonce retries and both s ranges. | Hash and RFC 6979 behavior, RNG quality and progress are inputs. Counts exclude the nonce generator's internal hashes. No termination claim for unbounded rejection sampling. |
| Wire | [Common](Common.lean) checks big-endian round trips, raw bounds, both DER component widths and SEC1 rejection conditions. After the external reader returns the two unsigned magnitudes, Lean checks their positions in the raw buffer and proves restoration of every leading zero for valid signatures. | The DER reader supplies canonical, fully consumed unsigned integers. On-curve validation, decompression and the Rust byte loops are trusted. Acceptance of high s here concerns parsing. |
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
or replace eight times beta
with six times beta in the doubling calculation. The checker also requires
rejection of an undeclared assumption and a missing theorem. The result does
not establish full Rust refinement, compiler behavior, constant time, memory
safety or secret erasure.
