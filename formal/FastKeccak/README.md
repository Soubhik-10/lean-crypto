# Four-lane Keccak-256

Run `python3 scripts/check_fast_keccak.py` with the toolchain in
[lean-toolchain](../lean-toolchain). The checker authenticates the seven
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

The two- and four-lane fallback uses the existing lane-major permutation
proof. For the signing implementation the checker reads the rho/pi lane
map and chi order. Lean checks the generated constants and rotations.
For the standalone crate the checker matches parity, theta, rho/pi and
chi operands to the unrolled kernel and Lean compares its literal tables
with the reference. Both call sites must take consecutive groups and copy
the results back at the same offset. The group bounds and lane identities
establish reference output for each message, including the second pair
in a two-lane build. The 160-v1 helper returns the first 20 digest bytes.

The [audit](Audit.lean) requires named theorems and checks transitive axioms
against `propext`, `Classical.choice` and `Quot.sound`. Controls bypass the
outer source pin and change a constant, both kernels' rotations, the ternary
immediate, round limit, node threshold and portable lane order. Separate
controls remove a required theorem and inject an assumption.

## Assumptions

The Python recognizer is specialized to these exact sources. It trusts
the lowering of the byte-copy loops, unaligned loads and stores, casts,
word-level intrinsic semantics, componentwise vector operations, portable
loop summaries and Rust macro expansion. Changed files
require review even when their parsed constants are unchanged. The index
bounds do not prove pointer validity, instruction safety or hardware behavior.

The 160-v1 helper selects the fast kernel for 20-byte nodes only when the
build does not already target all three features and detection succeeds.
A build targeting all three features has AVX2 and uses four portable lanes.
The standalone crate uses detection directly. The proof trusts the detector
to require AVX2, AVX-512F, AVX-512VL and OS register-state support. It does
not translate the detector or the vector library or cover timing, side
channels, compiled machine code or long-input streaming.
