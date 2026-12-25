# leanSPHINCS 160-v1

The Lean proofs cover **reference signing and verification** and **scalar Rust
verification** for arbitrary signature slices. The translated cached key generator
agrees with the reference. Standalone key generation and Rust signing
remain partial.

## Inputs

[upstream.json](upstream.json) pins the [canonical specification](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean),
the [v0.25 verifier](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanSphincs.lean),
the Rust source snapshot at `1ffe6b35bd77553f391c4d1d63c8cf9f328a860c` and the
[two v0.25 fixtures](../../crates/sphincs/tests/vectors/v160/README.md).
The checker hashes each input and checks the translation against the current source tree.
The [144-bit proofs](../Current/README.md) retain their own pins and import roots.
The current source check covers **scalar AArch64 with only `v160` enabled**.
It checks the extraction's Cargo arguments and CPU flags. The 144-bit checker
requires its own complete five-configuration matrix. Neither check covers
the optional `fast-keccak` backend.

At `1dd82be`, Charon extracted all five 160-v1 configurations. Aeneas
rejected SSE2 and AVX2 with and without assembly. It reported unsupported
outer loop exits in `find_randomizer` and `find_encoding` and a context mismatch
in the batched FORS signer. The x86 results obtained at `46ff406` apply only
to that older source. The new scalar check uses a separate, fresh extraction.

## What the kernel checks

| Module | Result |
| --- | --- |
| [Semantics](Semantics.lean) | Running the specification with leanVM's forward Keccak permutation gives leanVM's hash, chain and path computations. |
| [Encoding](Encoding.lean) | Public seed then root, all 40 message bytes after the frame, and concatenation of the 20-byte randomizer, 17 FORS openings and three layers reconstruct the original bytes. Each layer preserves the counter, chain values and path in order. |
| [Digest](Digest.lean), [Verify](Verify.lean) | `V160.verify_slices` equates the specification verdict with the length-guarded v0.25 verifier on **every** key, message and signature byte list. Only lengths 40, 40 and 6,772 reach the typed verifier. |
| [Adapter](Adapter.lean) | With leanVM recovery, the [shared 160-v1 adapter](../Adapters/V160.lean) agrees with the reference verifier for every signature slice. Its input to the message digest preserves all 40 message bytes. |
| [Roots](Roots.lean), [Openings](Openings.lean) | For any in-range leaf, climbing the sibling path reaches the root of the constructed tree. The 17 FORS openings occupy 3,740 bytes and reconstruct the FORS public key signed by the bottom layer. |
| [Chains](Chains.lean), [Layers](Layers.lean) | The signed WOTS+C chains resume at their encoded digits. Each lower layer recovers its rebuilt root. At the top, the kept subtree and ten right siblings recover the key-generation root. |
| [Roundtrip](Roundtrip.lean) | `V160.sign_verify` proves that for every 32-byte seed and 40-byte message, every successful standard-profile `Spec.sign` result passes the v0.25 verifier with the generated public key. This uses the actual signature bytes and allows either bounded search to fail. |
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
| [BuildTop](BuildTop.lean) | Rust fills all 1,024 leaf slots and builds the ten internal rows. It reads ten 20-byte surrogate siblings and hashes the upper ten levels. Replacing slot one with the resulting root preserves all cached path slots. `cached_keygen` discharges the condition in `cached_public_key` for every 32-byte seed. The standalone public key still depends on the separate XMSS builder. |
| [Signer](Signer.lean), [Source](Source.lean) | Erasing the failure location from `signDetailed` recovers the specification's `Option` result. The translated cached and one-shot signers agree as computations, including all signature bytes or the exact Rust error and layer. |

The signing loop theorem starts at an arbitrary layer with the corresponding
remaining index, node, public seed prefix and byte offset. The result depends
on that layer's reference search returning `none`. It requires no correctness
hypothesis for the top cache or the preceding signature bytes. It does not
establish that successful earlier stages supply the reference state.

## Reuse and trust

The check uses the shared [field](../LeanCrypto/Bytes.lean),
[big-endian](../LeanCrypto/BigEndian.lean) and [Merkle](../LeanCrypto/Merkle.lean)
proofs. It reuses the [byte relations](../RustCrypto/Common/ByteRelations.lean),
[parser](../RustCrypto/Models/Parser.lean), [chunk model](../RustCrypto/Common/Chunks.lean)
and [Keccak bridge](../RustCrypto/Hash/Statement.lean). The v0.25 lane proof is
compiled under the bridge's existing import name. No 144-bit definition of
`Sphincs` enters the build. The new SHAKE reader models each read by dropping
the consumed prefix from the pinned sponge output. The seed proof checks
that two successive reads of 20 and 32 bytes agree with the single 52-byte
reference expansion of the 74-byte key-derivation input.

The trust boundary includes Lean, Charon and Aeneas, the prepared standard-library
model, the [external Rust interfaces](../RustCrypto/Models/FunsExternal.lean) for
Alloy Keccak, SHAKE256 and SIMD, and installed Lean dependencies. The forward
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
python3 -I scripts/check_sphincs_v160.py --translation-run "$(dirname "$report")"
cargo test --release --locked -p lean-sphincs --features v160 --tests
cargo test --release --locked -p lean-sphincs --tests
python3 -I -m unittest discover -s scripts -p 'test_*.py'
```

## Evidence and limits

The [source workflow](../../.github/workflows/sphincs-source.yml) runs a
separate 160-v1 job nightly and on manual dispatch. Its `sphincs-v160-scalar-evidence`
artifact contains the extraction manifest, translation report, standard-library
model manifest, audit logs and proof evidence. A successful run writes
`formal/.cache/v160-runs/<run>/evidence.json` with source and module hashes.
The controls must reject a missing required theorem, an injected axiom and
a translated WOTS+C target changed from 375 to 374 with the expected diagnostics.

| Local check | SHA-256 |
| --- | --- |
| Scalar extraction manifest at `1dd82be` | `4cba4ccce7c117e265f5d2dfa3212407413e5b99374320c6234732152fd5a34f` |
| Scalar translation report at `1dd82be` | `f4c13a147a2397327e35c15f4043393fadd4fd95a67d7751a4dcb9f7b9b55321` |
| Historical five-configuration report at `46ff406` | `ff6159a6018013c70b0ae0b856f755def65210883184dc9646cb6e9364766424` |

The [Rust vector tests](../../crates/sphincs/tests/v160.rs) cover public
keys, both signing paths, wrong lengths, cross-format rejection and byte
mutations. The known-answer message ends in `ff 06 0d 14`. These are finite
interoperability checks. AArch64 was translated for the proof only.

## Open obligations

The standalone XMSS builder still needs a proof. The Rust
signer needs proofs of FORS and successful layer signing, including the search,
request and path preconditions at each layer. Acceptance of signatures from
the reference signer leaves the Rust signing round trip open. Current x86
signing needs translation support and fresh proofs for its batched operations.

The [Rust wrapper](../../crates/crypto/src/sphincs.rs) re-exports the 36-byte
API. Its [manifest](../../crates/crypto/Cargo.toml) does not enable v160.
The shared Lean adapter proof uses concrete leanVM recovery. It cannot
certify Rust dispatch until the wrapper exposes that variant.
