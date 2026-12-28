# leanSPHINCS 160-v1

The Lean proofs connect scalar Rust key generation, signing and verification
to the reference. For every 32-byte seed and 40-byte message, a successful
signature verifies under the generated key. Signing can also return either
bounded-search error. The verifier proof covers arbitrary signature slices.

## Inputs

[upstream.json](upstream.json) pins the [canonical specification](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean),
the [v0.26.0 verifier](https://github.com/leanEthereum/leanVM/blob/5693a0f899bf77f02e59c567e88c8ac22302555a/formal/Spec/Schemes/LeanSphincs.lean),
the Rust source snapshot and the
[two fixture files](../../crates/sphincs/tests/vectors/v160/README.md)
originally taken from [v0.25.0](https://github.com/leanEthereum/leanVM/tree/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/crates/lean_sphincs/tests/lean_sphincs).
The pinned vectors are unchanged in v0.26.0.
The checker hashes each input and checks the translation against the current source tree.
The crate root re-exports the same items as `lean_sphincs::v160`, preserving
the translated module paths. The `v160` feature remains available for existing
callers. Charon extracts scalar AArch64 with only that feature enabled.
The checker verifies the extraction's Cargo arguments and CPU flags. The
audit also checks a model of the `v160-parallel` fork using the scalar
kernels. The production checker then composes the accelerated lane and fork
models under explicit external hash and scheduling contracts.

With the Rust sources at `e284a29`, Charon extracted all five configurations
with `--features v160`. Pinned Aeneas translated the scalar build. For SSE2
and AVX2, with and without assembly, it rejected outer loop exits in
`find_randomizer` and `find_encoding` and failed to match contexts at the
mutable group loop in `fors::sign` (`fors.rs:204–208`). The x86 results at
`46ff406` apply only to that older source. The scalar proof uses a separate,
fresh extraction.
The [x86 checker](check_x86.py) now lowers the selected schedules directly
from structured Charon LLBC. The four fallback builds each get their own
source and kernel evidence. The original whole-crate Aeneas translation
still fails on the x86 loops.

## What the kernel checks

| Module | Result |
| --- | --- |
| [Semantics](Semantics.lean) | Running the specification with leanVM's forward Keccak permutation gives leanVM's hash, chain and path computations. |
| [Encoding](Encoding.lean) | Public seed then root, all 40 message bytes after the frame, and concatenation of the 20-byte randomizer, 17 FORS openings and three layers reconstruct the original bytes. Each layer preserves the counter, chain values and path in order. |
| [Digest](Digest.lean), [Verify](Verify.lean) | `V160.verify_slices` equates the specification verdict with the length-guarded v0.26.0 verifier on **every** key, message and signature byte list. Only lengths 40, 40 and 6,772 reach the typed verifier. |
| [Adapter](Adapter.lean) | With leanVM recovery, the [shared 160-v1 adapter](../Adapters/V160.lean) agrees with the reference verifier for every signature slice. Its input to the message digest preserves all 40 message bytes. |
| [Facade](Facade.lean) | Both translated `scheme` methods return `LeanSphincs160`. `verifying_key`, `From` and `AsRef` preserve all 40 bytes. `Signer::sign` forwards the entire message and preserves the exact signature or search error, including its layer. `Verifier::verify` agrees with the adapter on arbitrary slices, rejects lengths other than 6,772 and accepts successful signatures under the generated key. |
| [Roots](Roots.lean), [Openings](Openings.lean) | For any in-range leaf, climbing the sibling path reaches the root of the constructed tree. The 17 FORS openings occupy 3,740 bytes and reconstruct the FORS public key signed by the bottom layer. |
| [Chains](Chains.lean), [Layers](Layers.lean) | The signed WOTS+C chains resume at their encoded digits. Each lower layer recovers its rebuilt root. At the top, the kept subtree and ten right siblings recover the key-generation root. |
| [Roundtrip](Roundtrip.lean) | `V160.sign_verify` proves that for every 32-byte seed and 40-byte message, every successful standard-profile `Spec.sign` result passes the v0.26.0 verifier with the generated public key. This uses the actual signature bytes and allows either bounded search to fail. |
| [Source](Source.lean) | The translated constants match the standard profile. Seed expansion gives exactly the public seed and PRF bytes of `Spec.keygen`. The reader consumes complete fields. The public verifier rejects wrong signature lengths, passes the key and message through unchanged and compares a recovered root with the last 20 key bytes. |
| [Hash](Hash.lean), [Index](Index.lean) | The translated Rust message digest and initial randomizer match the reference hash bytes. The translated index uses the low 25 bits of bytes 22–25 and the low five bits of byte 26. The 17 FORS positions use the first 170 bits and the corresponding tree offsets. |
| [Wots](Wots.lean) | For a 32-byte digest and its 20-byte prefix, the translated decoder extracts the 40 high-order nibbles and accepts exactly at sum 375. The tree heights are 5, 5 and 20. |
| [Randomizer](Randomizer.lean) | For the standard kept height and matching public bytes, the Rust search agrees with the reference for every limit, including 160-bit wraparound and exhaustion. A cached signer with the reference public bytes returns `RandomizerExhausted` when the reference search fails. |
| [Counter](Counter.lean) | Given the reference seed and encoding address in the 42-byte hash prefix, the translated WOTS+C search preserves that prefix and agrees on the first counter, all digits and exhaustion for every limit up to 2³². |
| [PublicKey](PublicKey.lean) | If the tree constructor puts the reference root in cache slot one for the expanded public seed, `SigningKey.from_seed` retains the secret seed and writes the 40 public bytes in reference order. |
| [Path](Path.lean) | The Rust writer serializes exactly the requested prefix of complete 20-byte nodes. This covers both five-node paths, the ten-node FORS path and the twenty-node top path. |
| [Layer](Layer.lean), [Exhaustion](Exhaustion.lean) | The Rust layer split agrees with the reference position. Tree and domain writes establish the search prefix. An exhausted WOTS search leaves its output unchanged. At offsets 3,760, 4,664 and 5,568 the signing loop returns `CounterExhausted` with the exact layer. |
| [Cache](Cache.lean) | Given a cache matching the kept tree and surrogates, the translated top path and writer produce all 400 bytes in order for any kept leaf. |
| [Parent](Parent.lean), [Climb](Climb.lean) | The translated path reader and parent hashes reconstruct the reference root from a complete sibling path, preserving the remaining bytes. |
| [Walk](Walk.lean), [RecoverChains](RecoverChains.lean), [RecoverWots](RecoverWots.lean) | The translated WOTS recovery uses all 40 chain values and agrees with the reference on a complete field, including rejection of an invalid digit sum. |
| [RecoverLayer](RecoverLayer.lean) | For the correct seed and input index, Rust recovers the reference result at each layer. On success it preserves the seed, advances the index and consumes exactly 904 or 1,204 bytes. |
| [ForsClimb](ForsClimb.lean) | From the absolute FORS position, a leaf hash and ten siblings, Rust reconstructs the reference tree root and preserves the remaining input. |
| [RecoverFors](RecoverFors.lean) | From the digest and the framed tree address, Rust hashes each opening at its absolute leaf position, climbs ten levels and absorbs all 17 roots in order. It consumes exactly 3,740 bytes and returns the reference FORS key. |
| [Verifier](Verifier.lean) | `V160.Source.verify_reference` equates the translated scalar public verdict with the reference for every 40-byte key and message and every signature slice. It covers rejection at any layer and the final root comparison. `verify_signed` applies this to successful **reference** signatures. |
| [PublicLeaf](PublicLeaf.lean) | Successive 20-byte reads agree with the reference SHAKE stream, including reads across block boundaries. Rust derives the WOTS+C secrets and compresses the 40 chain endpoints in order to produce each public leaf. |
| [BuildTop](BuildTop.lean) | Rust fills all 1,024 leaf slots and builds the ten internal rows. It reads ten 20-byte surrogate siblings and hashes the upper ten levels. Replacing slot one with the resulting root preserves all cached path slots. `prepared_keygen` proves that the stored seed, serialized public key and cached paths match the same reference key for every 32-byte seed. |
| [Standalone](Standalone.lean) | The recursive XMSS builder returns the kept root and supplies both five-node paths during signing. `standalone_keygen` proves agreement of the 40 public bytes for every 32-byte seed. |
| [SignWots](SignWots.lean) | On successful search, scalar Rust writes the reference four-byte counter and all 40 chain values in order. It preserves the layer and tree address prefix for authentication. |
| [SignFors](SignFors.lean) | The scalar signer writes all 17 openings in order, including each selected secret and ten siblings. The compressed roots give the reference FORS public key. |
| [SignLayer](SignLayer.lean) | Each layer appends the counter, chains and path after the previous fields. The two rebuilt roots feed the next layers. At the top, signing uses the cached siblings. |
| [Signer](Signer.lean), [Source](Source.lean) | Erasing the failure location from `signDetailed` recovers the specification's `Option` result. The translated cached and one-shot signers agree as computations, including all signature bytes or the exact Rust error and layer. |

[SignPrepared](SignPrepared.lean) connects the search and serialization proofs
to the translated entry points. `sign_reference` equates the one-shot result
with `signDetailed`. It derives cache consistency from key generation. The
three layers start at offsets 3,760, 4,664 and 5,568 and finish at 6,772.
`signing_roundtrip` applies the verifier theorem to successful Rust signatures
and the standalone Rust public key. This does not assert that either bounded
search always succeeds.

## SSE2 and AVX2 fallback paths

The checker requires a complete, fresh Charon matrix. It checks the source
snapshot, extraction hashes, Cargo arguments, target CPU flags and the
little-endian 64-bit Linux target. It reads the selected calls, loop exits,
return values, array accesses and lane assignments from the extracted
bodies. The two searches have nested exits. The checker follows the local
copies into the returned tuple at each exit, including the counter cast.
It checks both branches of the FORS group loop and retains the single
unbatched opening after the 16 grouped trees.

[X86Lanes](X86Lanes.lean) proves order preservation for complete groups
and scalar tails. For WOTS recovery, a partial group may cross a step
boundary. The old suffix is disjoint from the new prefix because previously
active chains stay active. The gather and scatter updates on distinct
indices equal the sequential updates. Filtering the complete queue by
chain gives exactly the steps from its digit through 14. The FORS merge
test has the same low bit for every lane at each of the ten heights.

[X86Paths](X86Paths.lean) checks parent orientation, the AVX2 low-byte
step update, WOTS endpoints, grouped FORS openings and root recovery,
and the public verifier on arbitrary slices. [X86Source](X86Source.lean)
connects each extracted plan to the checked scalar Rust interface for
key generation, prepared and one-shot signing, and verification. Equality
uses the detailed result, including randomizer exhaustion and the layer
of counter exhaustion.

The source-specific lowering is trusted. It projects control flow and
ordered lane operations, including the scalar tails. It assumes Rust
copies, iterator and array behavior, address construction, reader state,
and the correspondence of one lane's tree stack with the serial tree
semantics. It does not prove a general translation of Rust memory or the
mutable FORS stack. SIMD hashing assumes independent Keccak results for
the lane inputs in order. With `asm-keccak`, the external Alloy implementation
must return the same Keccak bytes for every input and preserve the
incremental update order. No assembly instructions or optional fast
kernel are verified by this check.

## Parallel cached signing

[Fork.lean](Fork.lean) models the two fork levels in each 32-leaf lower tree.
The four eight-leaf jobs call the translated `build_subtree` at their absolute
indices. The two children start with separate copies of the same hash address.
Only the child containing the target has a writable path. The other receives
an empty slice. Each join writes the opposite root at the child height and
calls the translated `tree_parent` with the left root first.

[Parallel.lean](Parallel.lean) proves `fork_eq_serial` for every target from
0 through 31 and any initial five-node buffer. It equates the complete path,
root and preserved address prefix. `sign_parallel_eq_cached` and
`sign_parallel_eq_one_shot` equate the full Rust results, including the exact
failure layer. Key construction supplies the cache invariant for every seed.

The [source recognizer](../../scripts/sphincs_parallel.py) accepts the specific
Rust split, clone, ordered calls, sibling write and pool forwarding used here.
It rejects deliberate source changes independently of the source pin. It
specializes the four affected scalar Aeneas functions by replacing the lower
XMSS call with the fork model. The runner then replays the scalar exhaustion,
layer and signer proofs against those functions in `LeanSphincs/ForkSigner.lean`.
The named theorem audit checks this specialization and both equivalences.

The recognizer and its mapping of Rust operations to Lean are trusted. This
model assumes value-copying `Clone`, disjoint endpoint slices and a normally
returning Rayon execution that runs each closure once and returns the pair
in argument order. It makes no claim about Rayon internals, thread scheduling,
worker failure, platform-specific acceleration or generated machine code.

## Production feature boundaries

[The production checker](check_production.py) records the Rust sources, lockfile,
compiler, target flags, feature selections and dependencies in `Production.json`.
It queries `rustc --print cfg` for the four Linux profiles below. The 16 feature
combinations per profile share the same parametric proofs. The inventory
describes selection and does not imply that 64 binaries were built.

| Target profile | Ordinary node width | Fast node width | Message width |
| --- | --- | --- | --- |
| AArch64 | scalar | scalar | scalar |
| x86-64 SSE2 | 2 | 4 | 2 |
| x86-64-v3 AVX2 | 4 | 4 | 4 |
| x86-64-v4 native AVX-512 | 4 | 4 portable | 4 |

`fast-keccak` switches the SSE2 and AVX2 node helper to runtime dispatch.
The accelerated path requires a sound AVX2, AVX-512F and AVX-512VL probe
and OS register support. The fallback copies consecutive portable groups.
[ProductionLanes](ProductionLanes.lean) checks the 42-byte prefix,
left/right order, truncated node outputs and the scalar remainder after
complete groups. In the 120-byte message input the third little-endian
word contains four randomizer bytes and four key bytes. The proof checks
that ORing three zero-extended words into the template preserves the key,
padding and all 32 digest bytes in each portable lane.

[Production](Production.lean) projects an arbitrary slot of the checked
permutation through the reference oracle. Other slots can contain unrelated
states. It checks the full randomizer scan, including first-hit order and
the scalar suffix, and links the wrapped counter inputs to the translated
codeword check. The node width drives the three layer searches. The
`v160-parallel` entry uses the same pool, address, split and join assumptions
as the fork proof above. It agrees on every lower path, cached public tree,
successful 6,772-byte output, randomizer exhaustion and counter exhaustion
with its exact layer. Repeated calls share the same immutable key. The
caller still accounts for all requests against the per-seed limit. The
verifier accepts arbitrary slices as input and the round trip requires
a successful search.

### Shared SHAKE256 and FORS

For `shared-shake`, [Reader](Reader.lean) relates the optimized reader's
200-byte state to the scalar translation's 25 words. For a 42-byte prefix
and a 32-byte seed, the padding and every squeeze block agree. Each read
returns the same bytes and preserves the next offset, including across
136-byte boundaries. The two key expansion reads supply the public seed
and PRF in `Production.shared_key`. The one-shot, cached and parallel
contracts in `shared_sign` preserve the resulting bytes or detailed error.
The WOTS+C and FORS proofs check the next 20 bytes at offset `20 * i`.
Advancing one FORS lane leaves every other reader unchanged.

[ProductionFors](ProductionFors.lean) projects the batched stack onto the
[serial traversal](../Dsa/Native/SlhTree.lean). After 1,024 leaves the
root, selected secret and ten sibling slots agree with the same Merkle tree.
Climbing the recorded path reconstructs that root. The proof uses the node
dispatch contracts and the first lane's merge condition. It takes the
29-byte base, key index and selected leaves as inputs. The final scalar
opening is outside the batched loop.

[ForsEncoding](ForsEncoding.lean) derives the 29-byte address prefix from
the public seed and tree, and all 17 choices from the selected digest.
It relates global stack positions to local Merkle rows, including the
sibling at each height. Complete groups use the selected node width. A
single-lane traversal represents the serial remainder. Concatenating the
openings in tree order gives 3,740 bytes and the roots reproduce the FORS
public key. `grouped_eq` substitutes these values into the three layer
searches. `shared_entries` applies the result to one-shot, cached and pool
signing, including randomizer exhaustion and layer-specific counter errors.
`verifier` covers arbitrary signature slices and `success` checks acceptance
of successful signatures.

The [production audit](ProductionAudit.lean) regenerates the shared stream
and 160-v1 reader bindings directly from two release MIR invocations for
`lean-shake` and `lean-sphincs`. The library job additionally generates
the three DSA inputs for [its separate proofs](../SharedShake/Dsa.lean).
Each job logs the invocation count and elapsed time for this step.
Controls change the reader selection, reset a
lane, alter a sibling or stack slot, swap lanes and change dispatch. The
Rust recognizers, mapping from slices to slots, SIMD and scheduler contracts,
[dispatch assumptions](../FastKeccak/README.md), external `sha3` and Alloy
hashes (including assembly) remain trusted. The ordered openings are a
projection of the source under those contracts. Whole-crate x86 translation
remains separate.

## Reuse and trust

The check uses the shared [field](../LeanCrypto/Bytes.lean),
[big-endian](../LeanCrypto/BigEndian.lean) and [Merkle](../LeanCrypto/Merkle.lean)
proofs. It reuses the [byte relations](../RustCrypto/Common/ByteRelations.lean),
[parser](../RustCrypto/Models/Parser.lean), [chunk model](../RustCrypto/Common/Chunks.lean)
and [Keccak bridge](../RustCrypto/Hash/Statement.lean). The v0.26.0 lane proof is
compiled under the bridge's existing import name. No 144-bit definition of
`Sphincs` enters the build. The new SHAKE reader models each read by dropping
the consumed prefix from the pinned sponge output. The seed proof checks
that two successive reads of 20 and 32 bytes agree with the single 52-byte
reference expansion of the 74-byte key-derivation input.

The trust boundary includes Lean, Charon and Aeneas, the prepared standard-library
model, the [external Rust interfaces](../RustCrypto/Models/FunsExternal.lean) for
Alloy Keccak, SHAKE256, SIMD and byte-array zeroization, and installed Lean
dependencies. The zeroize contract returns an all-zero byte array. The
signing proofs check returned values and errors. The [cleanup audit](../Cleanup.md)
checks when named storage is cleared, including discarded signatures. Neither
result establishes physical erasure of compiler copies. The forward
oracle uses leanVM's concrete permutation. Coin and inverse answers in
`Semantics.lean` are unused by these deterministic algorithms. The runner
checks the reference sources and toolchain version and relies on the caller's
prebuilt dependency path. The [audit](Audit.lean) requires the named contracts
and checks their transitive assumptions against `propext`, `Classical.choice`
and `Quot.sound`. This provides no security bound, side-channel guarantee or
machine-code verification.

## Reproduction

Use the tools in [extractor.json](../extractor.json), including the AArch64
Rust target, and the [source workflow](../../.github/workflows/sphincs-source.yml)
through preparation of the observable standard-library model and [EthLib](../ethlib.json).
Use Lean 4.36.0 and the dependencies from the specification's
[Lake manifest](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/lake-manifest.json).
The local check used VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6` and
mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

From the repository root in Bash, set `RUNTIME` to the prepared proof runtime
and `SCHEME` to the canonical specification's built `formal` directory.
Run the workflow’s **Build the pinned 160-v1 specification dependencies** step
from the repository root. It builds the Rust proof imports in the same Mathlib
tree as the scheme. Use absolute paths. The checker fetches missing pinned Lean files into
`formal/.cache/v160-inputs` and checks their hashes before compiling.

```bash
set -eo pipefail
export LEAN_PATH="$RUNTIME/stdlib-model/.lake/build/lib/lean"
for lib in "$SCHEME"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" ]]; then
    LEAN_PATH="$LEAN_PATH:$lib"
  fi
done
extract=$(python3 -I scripts/extract_sphincs.py --charon "$(command -v charon)" --v160 --variant scalar | tail -1)
report=$(python3 -I scripts/translate_sphincs.py --v160-scalar --aeneas "$(command -v aeneas)" \
  --extraction-run "$extract" | tail -1)
evidence=$(python3 -I scripts/check_sphincs_v160.py --translation-run "$(dirname "$report")" | tail -1)
python3 -I formal/V160/check_search.py "$evidence"
rustup toolchain install 1.97.1 --profile minimal
python3 -I -B formal/V160/check_production.py "$evidence"
python3 -I formal/V160/check_facade.py "$evidence" "$(dirname "$report")"
python3 -I -B formal/V160/check_x86.py "$evidence" --translation-run "$(dirname "$report")"
cargo test --release --locked -p lean-sphincs --tests
python3 -I -m unittest discover -s scripts -p 'test_*.py'
```

To reproduce the whole-crate diagnostics separately, use the complete
matrix. The compatibility feature must be enabled on all five profiles or
none. Scalar-only translation still requires it. The second command writes
each profile's `aeneas.log` and a combined `report.json`, then exits nonzero
when any translation fails.

```bash
matrix=$(python3 -I scripts/extract_sphincs.py --charon "$(command -v charon)" --v160 | tail -1)
python3 -I scripts/translate_sphincs.py --aeneas "$(command -v aeneas)" --extraction-run "$matrix"
```

## Evidence and limits

The [source workflow](../../.github/workflows/sphincs-source.yml) runs a
separate 160-v1 job nightly and on manual dispatch. Its `sphincs-v160-scalar-evidence`
artifact contains the extraction manifest, translation report, standard-library
model manifest, specialized signer, audit logs and proof evidence. A successful run writes
`formal/.cache/v160-runs/<run>/evidence.json` with source and module hashes.
The controls must reject a missing required theorem, an injected axiom and
a translated WOTS+C target changed from 375 to 374 with the expected diagnostics.

The [x86 search checker](check_search.py) verifies the scalar evidence and
source hashes before matching the SSE2 and AVX2 search loops. Under lane-wise
hash agreement, [X86Search](X86Search.lean) checks search order, scalar tails
and error priority with the remaining signing stages modeled as scalar.
`X86Search.json` links this audit to the scalar evidence. The daily job
extracts scalar once, then extracts and checks each of the four x86 profiles
sequentially. It checks the original revision, source hashes, target flags,
tool binaries and translation report before reusing the scalar result.
For a standalone five-profile extraction, pass its directory in place of
`--translation-run` and its argument. Each directory under
`formal/.cache/x86-runs/<run>/` retains a generated selection, source and
body hashes, [axiom audit](X86SourceAudit.lean), and negative controls.
Each attempted profile records its duration and outcome in `result.json`.
A local failure leaves a diagnostic log and the remaining profiles run.
Invalid shared inputs stop the check. Coverage requires all four profiles
and rejection of a missing variant, stale translation, wrong indexed
result and reversed lane order.

The [facade checker](check_facade.py) translates [the Rust trait implementations](../../crates/crypto/src/sphincs.rs)
with the same scalar target and tools, enabling only `sphincs,lean-sphincs/v160`.
It imports the checked scalar definitions in place of external stubs and
qualifies the generated public-key accessor with `impl` to distinguish it
from the field. It keeps the generated trait dictionaries and method bodies,
excluding unrelated derives. [FacadeAudit](FacadeAudit.lean) checks the named
theorems and their dependencies. `Facade.json` records source, translation
and scalar evidence hashes. Two controls type-check modified bindings and
require the proofs to fail when the scheme tags change or the last message
byte is replaced with zero.

| Local check | SHA-256 |
| --- | --- |
| Failed five-configuration report using Rust sources at `e284a29` | `943882fd00ab0a2723692e7437ddd797f2ba1cbf471eecc8a41521a527abce18` |
| Scalar extraction manifest at `1d897ee` | `3af25ee111f988e45a4dc3f91143a9f64cc495f96d837d34246758e6b8a49517` |
| Scalar translation report at `1d897ee` | `32ef24d36c4a0939751ba64e9194dc5fa259b6f39f3295ca61173f8fcae95c20` |
| Failed five-configuration report at `1d897ee` | `6e29866974840244d26cfe73ba397890ef968673c99cee4ab7f28f07590f7d98` |
| Historical five-configuration report at `46ff406` | `ff6159a6018013c70b0ae0b856f755def65210883184dc9646cb6e9364766424` |

The [Rust vector tests](../../crates/sphincs/tests/v160.rs) cover public
keys, signing paths and cross-format rejection. The [conformance
tests](../../crates/sphincs/tests/conformance.rs) cover length errors and
byte mutations. The known-answer message ends in `ff 06 0d 14`. These are
finite interoperability checks.
