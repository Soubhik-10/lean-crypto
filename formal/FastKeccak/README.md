# Four-lane Keccak-256

Run `python3 scripts/check_fast_keccak.py` with the toolchain in
[lean-toolchain](../lean-toolchain). The checker authenticates the nine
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
and output ranges. [Access](Access.lean) specializes the lane theorem to the common Rust
length. It proves bit by bit that the full-word array, the delimited tail
and the zero state beyond it give the staged input. The stored word and
lane indices determine the destination slice. The resulting bytes equal
the reference digest for each message.

The source checker matches the local scopes from initialization through
each immediate intrinsic call. Both loads borrow the start of a live
four-word local. The store takes the mutable base of a fresh zeroed
local and precedes the reads of that local. None of these pointers
escape. Lean represents each such array by four initialized UInt64 values
and proves that every offset below 32 has an initialized byte in that
same array. No vector alignment is needed.

The two- and four-lane fallback uses the existing lane-major permutation
proof. For the signing implementation the checker reads the rho/pi lane
map and chi order. Lean checks the generated constants and rotations.
For the standalone crate the checker matches parity, theta, rho/pi and
chi operands to the unrolled kernel and Lean compares its literal tables
with the reference. Both call sites must take consecutive groups and copy
the results back at the same offset. The group bounds and lane identities
establish reference output for each message, including the second pair
in a two-lane build. The leanSPHINCS helper returns the first 20 digest bytes.
The two whole words and four bytes copied by its portable path give the
same prefix as the accelerated path.

[Dispatch](Dispatch.lean) covers both x86-64 SSE2 callers. With
`fast-keccak`, the signing helper requires 20-byte nodes and skips the
accelerated kernel when the build already targets all three features.
Such builds have four portable lanes. The standalone detector can still
select the accelerated kernel. Both accelerated calls require AVX2,
AVX-512F, AVX-512VL and OS support for the corresponding register state.

The [audit](Audit.lean) requires named theorems and checks transitive axioms
against `propext`, `Classical.choice` and `Quot.sound`. Controls bypass the
outer source pin and change a constant, both kernels' rotations, the ternary
immediate, round limit, node threshold and portable lane order. The checker
also rejects a shifted store, a shortened partial array and a missing
detector feature. Separate controls remove a required theorem and inject an assumption.

## Assumptions

The source recognizer, lowering to typed locals, Rust array layout,
borrow and cast semantics, and compiler are trusted. The lifetime check is
lexical. Lean does not model arbitrary pointers or prove Rust provenance.
The intrinsic contract assumes an unaligned load or store transfers all
32 bytes in lane order. Componentwise vector operations, portable loop
lowering and Rust macro expansion also remain trusted.

`ValidTarget` assumes enabled target features are supported on the
executing CPU, including OS register support for native builds.
A positive runtime probe, including any cached result, must establish
the same hardware and OS conditions. Neither the detector, hardware nor
machine code is verified. Timing and side channels are outside scope.
See [KeccakStream](../KeccakStream/README.md) for arbitrary-length inputs.
