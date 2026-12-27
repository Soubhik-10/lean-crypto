# Shared verification library

Import `LeanCrypto` or an individual module with the Lean version in
[lean-toolchain](../lean-toolchain). The library uses standard Lean types and
does not depend on a scheme's generated Rust names or parameter constants.

| Module | Reusable contracts |
| --- | --- |
| `Bytes` | Fixed-width fields, exact parsing, flattening and chunk recovery |
| `BigEndian` | Byte and bounded-integer encoding round trips |
| `Hash` | Fixed-output truncation and XOF length, cursor and prefix laws |
| `Merkle` | Ordered sibling paths and ancestor recovery with parameterized node operations |
| `OrderedPrefix` | Ordered concatenation and replacement of vector rows |
| `Signature` | Canonical codecs, typed sign/verify, framing, errors and conditional round trips |
| `Audit` | Required theorem inventories and transitive assumption checks, including private helpers |

Scheme proofs supply their own parameters and backend contracts. An adapter
round trip assumes the supplied backend's correctness; the library does not
turn that premise into a proof of the backend.

## SHAKE streams

[SHAKE128 and SHAKE256](Shake.lean) use the byte-aligned
[FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf) rates
of 168 and 136 bytes. A bytewise absorbing state can be copied after any
prefix. Finishing with two XORs agrees with absorbing the entire padded
tail, including the shared `0x9f` byte when only one byte remains. The
reader proof covers arbitrary offsets, empty reads and concatenation
across any number of blocks.

The [shared backend audit](../SharedShake/Audit.lean) runs with the
scheduled and manual [library job](../../.github/workflows/formal.yml).
Run `python3 scripts/check_shake.py` on x86-64 with Python 3.11+, the pinned
Lean toolchain and Rust 1.97.1. Each run builds fresh release MIR for
[`lean-shake`](../../crates/shake/src/lib.rs), checks the initial state,
both clones and the full finalizer basic blocks, and generates Lean
definitions for the four rate aliases, suffix, final bit, permutation
tables, lane mapping and cursor increments. The audit records the MIR,
bindings, versions, input hashes and rejected mutations under
`formal/.cache/library-evidence/shake-*/`.

[Contracts](../SharedShake/Contracts.lean) proves that the word XORs and
little-endian serialization agree with the byte model. The reader keeps
the finalizer's pending permutation across zero-length reads. After any
two reads it returns the requested slices and names the next byte, even
at a rate boundary. Instantiating the permutation with the pinned EthLib
Keccak-f[1600] model uses the [independent-lane proof](../Batching/Keccak.lean).
The fused model requires componentwise operations in the original lane order.

[Lanes](../SharedShake/Lanes.lean) checks the [shared kernel](../../crates/keccak-lanes/src/lib.rs)
at widths two (SSE2) and four (AVX2). The translator consumes the complete
module and checks the zero-shift branch, round expressions and loop shape.
Lean compares the extracted constants and schedule with all 24 reference
rounds. Projecting any message after little-endian packing, permutation and
unpacking gives the scalar Keccak result for that message. The checker
rejects a changed shift, swapped outputs, wrong width, skipped round or
changed constant independently of source hashes. The proof assumes that
`wide` implements componentwise shifts and Boolean operations in array
order, that the CPU and OS support the selected instructions, and that
Rust integer and byte conversions and compiler lowering preserve those
semantics.

[Optimized](../SharedShake/Optimized.lean) checks the in-place scalar
round on arbitrary words, including the scatter map and the tables from
MIR. The 24-round proof uses the same reference schedule as the other
Keccak kernels. For both rates the proof compares the aligned word and
single-byte branches to the bytewise operations. Recomputing the split
on the unconsumed suffix gives the same remaining length inside a block.
Induction on the remaining bytes proves the complete state, cursor and
output, including a cloned prefix, pending final block and split reads.

The source recognizer checks the scalar loop bodies. The MIR checker
matches the slice offsets, empty exits, increments, block size and
alignment guards separately from the whole control-flow hashes.
Shifting either aligned copy or advancing on an empty read fails even
when those hashes are refreshed. Lean rejects changes to a rate, rotation
or padding suffix. The audit permits only `propext`, `Classical.choice`
and `Quot.sound` and rejects a missing theorem or injected assumption.
The narrow translation to the word and byte operations, Rust slice and
integer semantics, compiler, dependencies and hardware remain trusted.

The runner also builds the three consumers with `shared-shake` enabled
and checks the local Cargo dependencies. It accepts only the reviewed
MIR methods and basic blocks. For generic call sites it matches the
reviewed Rust updates, arguments and slice lengths. Lean checks the
generated profiles, domain values and input order. Changing the matrix
order in MIR or swapping context and message in Rust must fail in Lean.
Recreating a FORS reader for each leaf must fail source recognition.

| Scalar calls | Checked stream contracts |
| --- | --- |
| [ML-DSA](../../crates/ml-dsa/src/native/polynomial.rs) `uniform`, `seeded_xof`, `sample_eta` | After any number of refills on one reader, the next 168 or 136 bytes match SHAKE128 on rho, column, row or SHAKE256 on the seed and little-endian nonce, respectively. |
| [SLH-DSA](../../crates/slh-dsa/src/algorithm/hash.rs) `Hashes::new`, `node`, `parent` | A copy of the seeded state absorbs the 32-byte address followed by the value or both children in order. The first N bytes match one-shot SHAKE256. |
| [160-v1](../../crates/sphincs/src/signing.rs) `expand_key` and [HashContext](../../crates/sphincs/src/hash.rs) | The tag, kept height and domain form the exact 42-byte prefix before the 32-byte seed. Two reads on the same reader produce the first 20 bytes and the next 32 bytes. |

The library checks both the [DSA consumers](../SharedShake/Dsa.lean)
and the [160-v1 reader](../SharedShake/Contracts.lean) for these production
uses of `shared-shake`.

* ML-DSA-44 and ML-DSA-65 split the 128-byte expansion after bytes 32
  and 96. Both hash the encoded key and the pure-mode message, then bind
  the signing key bytes, randomness and representative in that order.
  Each mask reads 576 or 640 bytes after a little-endian nonce. Ordered
  packed rows produce a 32- or 48-byte challenge. The next trial byte
  after eight sign bytes and k prior trials is at offset 8 + k.
* Both SLH-DSA pure-mode calls append the zero domain byte, context
  length, context and message after their respective prefixes. Digest
  sizes for the three profiles are 30, 47 and 49. The WOTS+ and FORS
  compression proofs start from a cloned public seed and absorb the
  addressed chain ends or roots in order, including grouped slices and
  scalar tails. The values supplied by those groups are inputs.
* The 160-v1 address base contains the public seed, layer and tree.
  WOTS+ domain 5 starts at position zero. FORS domain 6 starts at the
  tree index times 1,024. The kth 20-byte read uses offset 20k even
  across a rate boundary. Reading one FORS tree preserves every other
  reader position.

The scalar MIR check exposes `Poly::uniform` with `cfg(test)`. The
[DSA audit](../Dsa/Native/Audit.lean) separately checks the production
source guards. On x86-64 with SSE2, ML-DSA uses the shared lane kernel
for matrix expansion. SLH-DSA uses it for full groups of short nodes
and parents. Other targets and the remaining short nodes use scalar
calls. The `shared-shake` feature selects the in-tree scalar reader.
Without it, the external reader must satisfy the same SHAKE interface.

The two audits share the `LeanCrypto.Shake.Contract` type. The kernel
proof supplies the word and permutation laws used by the
[matrix](../Dsa/Native/MlMatrix.lean) and
[short-hash](../Dsa/Native/SlhBatch.lean) proofs. The translation trusts
Rust target selection, slice operations, byte grouping, inlined reader
updates and the digest traits' `chain` and `finalize_xof_into` semantics.
[Execution tests](../../crates/shake/tests/shake.rs) and
[timings](../../crates/shake/benchmarks/README.md) provide separate evidence.

## Adapter claims

[160-v1](../Adapters/V160.lean) models the 40-byte key and message, the
`leanSPHINCS:160-v1` frame and the 6,772-byte signature. The digest input preserves
all 40 message bytes. The slice verifier agrees with typed verification for every
input, including a failed recovery or a wrong length. A successful signature
verifies **if** the supplied key, signing and recovery functions satisfy
`Backend.Correct`. This model leaves recovery and signing as parameters.

[ML-DSA-44](../Adapters/MlDsa44.lean) models the pure mode of
[FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf), Table 2
and algorithms 2 and 3. It rejects contexts longer than 255 bytes and failed
key or signature decodes, including widths other than 1,312 and 2,420 bytes.
It propagates signing errors. The backend here consumes **already framed** bytes.
For an API that accepts context and message separately, prove its framing step
once. Passing a preframed message to such an API could frame it twice.

`frame_injective` proves that changing a valid context or message changes the
backend input. A claim that the backend rejects a signature on that changed
input requires a separate backend property. Neither adapter model proves a
Rust binding, algorithm correctness, unforgeability or constant-time execution.
The [160-v1 source proofs](../V160/README.md) bind the standalone Rust
implementation to the pinned reference separately.

[SHA-384 and SHA-512](../Adapters/Sha2.lean) model byte-aligned messages
under [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf),
sections 5 and 6. The initial words are checked by integer bounds on the
specified square roots. For bit lengths below 2^128, padding uses the minimum
number of zeros and encodes the exact bit count in big-endian order. Tails
through 111 bytes require one final block and longer tails require two.
The model proves 16-word block parsing, ordered output of six or eight words,
and equivalence between arbitrary updates and a single fold of padded blocks.

The [shared compression reference](../Adapters/Sha2Compression.lean) checks
the eighty constants by integer bounds on cube roots. The schedule preserves
its first sixteen words and satisfies the recurrence at every later index.
Each round reads an in-bounds word and constant. Feed-forward adds the final
working words modulo 2^64. Use `digest compressBlock` for either variant.
The streaming proof holds for any supplied compression function.
The [native SHA-2 check](../NativeSha2/README.md) connects the opt-in ECDSA
backend to this reference for P-384 and P-521.

The P-384 and P-521 input lemma covers the digest or an exact-width prehash
before scalar reduction. Both fit without truncation or shifting. Rust correspondence,
compiler and hardware behavior, and timing remain outside this proof. HMAC
and deterministic nonce generation separately require correct keyed hashing,
key handling, state transitions and candidate selection.

## Add and check a scheme

1. Put parameters and the adapter in `formal/Adapters/<Name>.lean` under
   `Adapters.<Name>`. Import only the modules needed. Give each fixed-width
   codec proofs of both round trip and canonical decoding. Use `Codec.field`
   for opaque bytes. A variable-width format needs its own parser proof.
2. Supply the backend operations and prove the adapter's success and failure
   branches. For ECDSA, specify the curve, message or digest boundary and
   signature encoding explicitly. For a new hash supply the output length and,
   for XOF slice equivalence, prefix stability. These laws imply no security bound.
3. Add the module and its required public theorems to
   [Adapters/Audit.lean](../Adapters/Audit.lean). The standalone audit loads
   compiled modules with their proof bodies. It rejects missing theorems, definitions
   substituted for theorems and dependencies outside `propext`, `Classical.choice`
   and `Quot.sound`. Add a negative control for any new failure boundary.
4. For source verification, pin the Rust snapshot, parameters, toolchains and
   reference model separately. Extract and translate each supported configuration.
   Prove contracts on the generated operations, using `Backend.verify_refines`
   to combine parser rejection and decoded-input agreement where applicable.
   Register the proof modules in the scheme's build and import them directly in
   its source audit. Pass the exact namespaces and required names to
   `LeanCrypto.audit`. Run `audit_controls` with the same imports and namespace.
   The [160-v1 runner](../../scripts/check_sphincs_v160.py) shows how to bind
   proof inputs, generated bodies and evidence to the same run.

From the repository root, run the standalone proofs and all negative controls.

```sh
python3 -I scripts/check_lean_library.py
```

For just the Lean build, run `lake build LeanCrypto Adapters` in `formal`.
The runner records model hashes, reference Rust file hashes and rejected
mutations under `formal/.cache/library-evidence/`. The hashes identify the inputs
for comparison. The [source workflow](../../.github/workflows/sphincs-source.yml)
checks translated scalar 160-v1 Rust bodies. The [DSA checker](../Dsa/README.md)
maintains its own source contracts and assumption audit.
