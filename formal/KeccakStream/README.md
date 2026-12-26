# Keccak-256 for arbitrary byte slices

Run `python3 scripts/check_keccak_stream.py` with the [pinned Lean toolchain](../lean-toolchain).
The daily library job stores the generated round, source hashes, audit
result and rejection logs in `formal/.cache/library-evidence/keccak-stream-*/`.

## Results

* [The checker](../../scripts/check_keccak_stream.py) reads the scalar
  parity operands, theta columns, in-place rotation cycle, chi rows and
  constants. Each non-origin lane is overwritten once. Reading the old
  value before each write determines the next rotation's input.
  [The round proof](Contracts.lean) checks the resulting state against
  the EthLib round on arbitrary input, then reuses the 24-round schedule
  theorem in [Batching](../Batching/Keccak.lean).
* [The byte lemmas](../Batching/Bytes.lean) relate the bit positions in
  each little-endian load to the source bytes. The block operation XORs
  exactly 17 lanes and preserves the other eight. Induction on the number
  of complete blocks establishes the state before the remainder.
* `scalar` proves equality of all 32 output bytes for every byte array.
  The remainder includes full words, followed by a zero-initialized word
  with the partial bytes and delimiter. An empty message and every exact
  multiple of 136 bytes receive a fresh padding block. At length 135 the
  two padding bits share a byte. Length 137 leaves one byte after the
  first complete block.
* `asm_eq` proves the same result for the assembly wrapper under
  `AssemblyContract`. For calls with at least 136 bytes and rate 136,
  `sha3_absorb` must return the canonical lane state after all complete
  blocks and the exact unconsumed byte count. The proof checks the
  wrapper's separate final call consumes a full block and leaves zero
  bytes. It does not verify the assembly routine.

The Rust source recognizer, macro lowering, integer and slice semantics,
compiler and hardware are trusted. The pinned files and block checks cover
the two wrappers and the scalar permutation. Changes to the rotation,
cycle order, either delimiter or either final block must fail independently of the outer
file hashes. The [audit](Audit.lean) checks named theorems and transitive
assumptions and rejects a missing theorem or an extra assumption. The
separate [short-input proof](../FastKeccak/README.md) covers SIMD dispatch.
