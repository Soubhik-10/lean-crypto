# Shared verification library

`LeanCrypto` builds with the Lean version in [lean-toolchain](../lean-toolchain).
The library uses Lean's standard types and has no generated Rust, scheme or
upstream-model imports. Import [LeanCrypto](../LeanCrypto.lean) or an individual
module. The audit code is a separate import so executable models need no metaprogramming imports.

## Proof inventory

| Original proof or model | Shared part | What stays with the scheme or backend |
| --- | --- | --- |
| [Serialization](../RustCrypto/Serialization) and [Merkle](../RustCrypto/Correctness/Merkle.lean) | [Bytes](Bytes.lean) uses `List UInt8` and `Vector UInt8 n`. Exact parsing, flattening and chunk recovery hold for arbitrary widths. Chunk recovery requires a positive width. | Aeneas slice bounds, reader state, Rust failures, counters and field layouts |
| [Big-endian bridge](../RustCrypto/Common/BigEndian.lean) | [BigEndian](BigEndian.lean) proves both byte and bounded-integer round trips. The bridge specializes these proofs to the pinned definitions. | Digest masks, address words and the [little-endian U64 lane bridge](../RustCrypto/Common/ByteBridge.lean) to EthLib |
| [FORS signing](../RustCrypto/Fors/Signing/Loop.lean) | [OrderedPrefix](OrderedPrefix.lean) proves ordered concatenation and replacement for arbitrary vector rows. The old `RustCrypto.OrderedPrefix.replace_next` inventory entry moved with its proof. | FORS dimensions, reader positions, opening size and root computation |
| [SHAKE256](../Implementation/Shake256.lean) and [hashing](../RustCrypto/Hash) | [Hash](Hash.lean) gives fixed-output truncation, XOF length, cursor and slice laws. Each read lemma requests only the property it needs. | The 144-bit model proves length and prefix stability for the pinned sponge. Domain tags, secret offsets, Keccak, SIMD and Rust library models remain local. |
| [Tree construction](../RustCrypto/Tree/Build) and [recovery](../RustCrypto/Correctness/Trees.lean) | [Merkle](Merkle.lean) takes a leaf function, a way to combine ordered children and a height/index-dependent parent. It proves sibling bounds and path recovery to any ancestor. | Breadth-first rows, XMSS and FORS addressing, cache coverage and release-specific tree heights |
| [Signing](../RustCrypto/Signing) and [verification](../RustCrypto/Verification) | [Signature](Signature.lean) covers canonical fixed-width codecs, typed sign/verify, exact errors, framed input, conditional round trips and verifier refinement. | Algorithm correctness, success conditions, variant dispatch and translated entry points |
| [Implementation](../Implementation/Axioms.lean) and [source audit](../RustCrypto/Audit/Source.lean) | [Audit](Audit.lean) checks required theorem names and transitive dependencies. [The runner](../../scripts/check_lean_library.py) supplies reusable missing-contract and injected-assumption controls. | Each consumer owns its inventory, generated names and configuration selection. The source gate still selects scalar, SSE2 or AVX2 contracts per extraction. |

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

The runner matches the optimized update, read and permutation loops against
reviewed hashes of their complete basic blocks. It trusts their bytewise
loop summaries, the scalar implementation of Keccak-f, the narrow Python
MIR translation, compiler, dependencies and hardware. The kernel checks
the translated parameters and contracts. The axiom audit permits only
`propext`, `Classical.choice` and `Quot.sound`. Changing the rate or suffix
in MIR must fail in Lean. Changing lane order or the reader offset must
fail the loop check. The audit also rejects a missing theorem or an
injected assumption.

The runner also builds the three consumers with `shared-shake` enabled
and checks the local Cargo dependencies. It accepts only the reviewed
MIR methods and basic blocks, leaving matrix argument order to Lean.
Swapping the row and column in MIR must fail `matrix_order`.

| Scalar calls | Checked stream contracts |
| --- | --- |
| [ML-DSA](../../crates/ml-dsa/src/native/polynomial.rs) `uniform`, `seeded_xof`, `sample_eta` | After any number of refills on one reader, the next 168 or 136 bytes match SHAKE128 on rho, column, row or SHAKE256 on the seed and little-endian nonce, respectively. |
| [SLH-DSA](../../crates/slh-dsa/src/algorithm/hash.rs) `Hashes::new`, `node`, `parent` | A copy of the seeded state absorbs the 32-byte address followed by the value or both children in order. The first N bytes match one-shot SHAKE256. |
| [160-v1](../../crates/sphincs/src/signing.rs) `expand_key` and [HashContext](../../crates/sphincs/src/hash.rs) | The tag, kept height and domain form the exact 42-byte prefix before the 32-byte seed. Two reads on the same reader produce the first 20 bytes and the next 32 bytes. |

The x86-64 SSE2 matrix and short-node kernels bypass the shared scalar
backend. A separate release build with `cfg(test)` exposes `Poly::uniform`
for this check. Its proof says nothing about dispatch to that method.
The trusted translation summarizes the selected calls, slice operations,
inlined reader updates and loop control. It assumes the checked target's
little-endian representation and the digest traits' `chain` and
`finalize_xof_into` semantics. SIMD implementations, rejection decisions,
signing and verification remain separate obligations.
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
The [144-bit certificate](../Current/README.md) applies only to the source and
parameters it records.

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
   The [144-bit runner](../../scripts/check_sphincs_source.py) shows how to bind
   proof inputs, generated bodies and evidence to the same run.

From the repository root, run the standalone proofs and all negative controls.

```sh
python3 -I scripts/check_lean_library.py
```

For just the Lean build, run `lake build LeanCrypto Adapters` in `formal`.
The runner records model hashes, reference Rust file hashes and rejected
mutations under `formal/.cache/library-evidence/`. The hashes identify the inputs
for comparison. Only the [source workflow](../../.github/workflows/sphincs-source.yml)
checks translated 144-bit Rust bodies. See the [144-bit guide](../Current/README.md)
for the independent model audit and executable comparisons.
