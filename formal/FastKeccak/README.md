# Four-lane Keccak-256

Run `python3 scripts/check_fast_keccak.py` with the toolchain in
[lean-toolchain](../lean-toolchain). The checker authenticates the four
reviewed Rust files, fetches hash-checked EthLib inputs and compiles the
[contracts](Contracts.lean) against generated definitions. The report,
bindings and rejection logs are under `formal/.cache/library-evidence/fast-keccak-*/`.

## Checked scope

The translator reads the Rust parity columns, theta operands, rho/pi source
indices and rotations, chi triples, iota constants and loop limits from the
[unrolled kernel](../../crates/sphincs/src/hash/avx512.rs). Lean checks both
XOR immediates and the chi truth table at every Boolean input. Rotations use
the EthLib word operation, with a separate check for the unrotated first word.
Projecting any message out of the fused round equals the reference round for
an arbitrary state. The schedule applies the 24 reference rounds in order.

The short-input contract accepts arbitrary byte strings shorter than 136
bytes, including empty inputs and 135-byte messages. It uses zero-extended
little-endian word loads. The final high bit is clear before the OR, including
when the first padding bit shares its byte. The four output words give the
32 reference bytes in order. The bound checks cover complete inputs, tails
and output ranges. The lane theorem permits independent messages even though
the Rust API uses one const-generic length for a whole batch.

The [audit](Audit.lean) requires named theorems and checks transitive axioms
against `propext`, `Classical.choice` and `Quot.sound`. Controls bypass the
outer source pin and change a constant, rotation, ternary immediate and round
limit. Separate controls remove a required theorem and inject an assumption.

## Assumptions

The Python recognizer is specialized to these exact sources. It trusts
the lowering of the byte-copy loops, unaligned loads and stores, casts,
word-level intrinsic semantics and Rust macro expansion. Changed files
require review even when their parsed constants are unchanged. The index
bounds do not prove pointer validity, instruction safety or hardware behavior.

For the 160-v1 batch helper the model requires 20-byte nodes, a build that
does not already target all three instructions and a positive runtime
detector. The detector is trusted to require AVX2, AVX-512F and AVX-512VL
and OS register-state support. The independent Keccak crate uses the runtime
detector directly. The dispatch theorem assumes correct fallback hashing
and checks the two- and four-message grouping indices. It does not translate
the feature detector, prove fallback library code or cover timing, side
channels, all compiled artifacts or long-input streaming.
