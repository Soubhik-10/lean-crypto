# leanSPHINCS 160-v1

The Lean proofs cover **reference signing and verification**, including successful
signatures, and selected translated Rust operations. Full Rust source refinement remains open.

## Inputs

[upstream.json](upstream.json) pins the [canonical specification](https://github.com/ethereum/lean-sphincs/blob/27c690a43fef4df2077002ab50bbbd0fd5c79f49/formal/Scheme/Spec.lean),
the [v0.25 verifier](https://github.com/leanEthereum/leanVM/blob/9e2be15fa108cebd2b374f20e7e5955af6cacdbf/formal/Spec/Schemes/LeanSphincs.lean),
the Rust source snapshot at `b3804f7145cce713aec12544ef239c017e3f2abc` and the
[two v0.25 fixtures](../../crates/sphincs/tests/vectors/v160/README.md).
The checker hashes each input and checks the translation against the current source tree.
The [144-bit proofs](../Current/README.md) retain their own pins and import roots.
The translation checks reject a report for the other feature set.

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
| [Signer](Signer.lean), [Source](Source.lean) | Erasing the failure location from `signDetailed` recovers the specification's `Option` result. The translated cached and one-shot signers agree as computations, including all signature bytes or the exact Rust error and layer. |

The cached-signing theorem proves totality of seed expansion and identifies the shared
prepared-signing call. It leaves totality and correctness of that call open. The
specification reports `none` on failure. The search proofs establish local
agreement. Proving that every Rust caller supplies the reference state and
propagates the right layer on failure still requires the tree and signing proofs.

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
Use absolute paths. The checker fetches missing pinned Lean files into
`formal/.cache/v160-inputs` and checks their hashes before compiling.

```bash
set -eo pipefail
export LEAN_PATH="$RUNTIME/stdlib-model/.lake/build/lib/lean:$PWD/formal/.lake/build/lib/lean"
for lib in "$SCHEME"/.lake/packages/*/.lake/build/lib/lean "$RUNTIME"/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" && "$lib" != "$RUNTIME/packages/aeneas/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$lib"
  fi
done
extract=$(python3 -I scripts/extract_sphincs.py --charon "$(command -v charon)" --v160 | tail -1)
report=$(python3 -I scripts/translate_sphincs.py --aeneas "$(command -v aeneas)" \
  --extraction-run "$extract" | tail -1)
python3 -I scripts/check_sphincs_v160.py --translation-run "$(dirname "$report")"
cargo test --release --locked -p lean-sphincs --features v160 --tests
cargo test --release --locked -p lean-sphincs --tests
python3 -I -m unittest discover -s scripts -p 'test_*.py'
```

Each run writes fresh Lean sources and logs under `formal/.cache/v160-runs/<run>/`.
Only a successful run writes `evidence.json`. It contains the pins, driver and
proof hashes, translation report hash, generated body hashes, per-configuration
audit results and the negative control. The runner recompiles a private scalar
copy with the WOTS+C target changed from 375 to 374 and requires failure at
the parameter theorem.

## Local evidence for 160-v1 on 2026-12-19

All five translations passed the kernel and assumption checks using Lean
4.36.0. The latest scalar audit checked 1,330 declarations. SSE2, AVX2 and their
assembly variants each checked 1,518. Changing the translated scalar target
to 374 failed at `V160.Source.parameters`. The combined audit also rejected an
injected assumption and a missing adapter theorem.

The seed proof and the subsequent round-trip and search proofs were checked
incrementally using the same checked Rust translations. The last pass rebuilt
all changed Lean modules and checked the combined audit for each backend.
The adapter pass used the shared Lean modules from the pinned workspace.
The earlier translations used `44ad95de`. Only the workspace `Cargo.toml` and
`Cargo.lock` changed among the extraction inputs. All 14 Rust source hashes
and the crate manifest match. The adapter pass reused those translations and
did not re-extract under the new lockfile. The commands above require a new
translation report for the updated pins. All stages rejected the changed target.

| Local artifact under `formal/.cache` | SHA-256 |
| --- | --- |
| `translation-runs/1797687193824319488/report.json` | `b0ad9da595102bacfb59040cabd7913ab1fb2115542877e66d909f038d846734` |
| `v160-runs/1797688804012481300/evidence.json` | `3ec9125bd485245109307263609047bd78321bf324e19a00e06240762eecb336` |
| `v160-runs/1797689343146893200/seed-evidence.json` | `1e8a454ca210c7c1de1a489a68f3071468564095cbecaf9e15f0d58d12c599e0` |
| `v160/continue/final/evidence.json` | `aebae745150e0d92fa3c8b0bdaaa8bc93b7646fc795fdc95dbb418dbd9bb16b1` |
| `v160/continue/merge/evidence.json` | `0aa9844b9f84aac81f1bba5cd30ff692f0ed9b705cf0a856c7dba66893ce40d8` |

The locked release tests passed with the `v160` feature
(18 passed) and without it (12 passed). Each run excluded the two ignored
exporters. The library and v160 integration targets also passed on AVX2,
SSE2 with assembly hashing, and AVX2 with assembly hashing. The AArch64
configuration was translated for the proof only. [The existing Rust tests](../../crates/sphincs/tests/v160.rs) check
public keys, both signing paths, wrong lengths, cross-format rejection and
single-byte mutations. The known-answer message ends in `ff 06 0d 14`.
A separate local execution of the pinned Lean verifier on the same known
answer and nine independent vectors gave all four expected acceptances and
six expected rejections. These are finite interoperability results.

All 31 local Python tests passed. The default and v160 translation reports
each passed only under their matching feature set. The [144-bit source check](https://github.com/Soubhik-10/lean-crypto/actions/runs/50498742013)
passed on the preceding proof revision `d0cc8100`. The full 144-bit source certificate was not
regenerated locally. The available 144-bit statement cache does not match
the revision required by that gate.

## Open obligations

Remaining proof obligations include Rust top-tree construction and key
generation, FORS and layer signing, cache and authentication path construction,
the inputs to the local search proofs, propagation of counter errors with the
correct layer, and internal verifier recovery (including grouped hashing).
The reference theorem does not establish an end-to-end Rust round trip.
The [Rust wrapper](../../crates/crypto/src/sphincs.rs) re-exports the 36-byte
API. Its [manifest](../../crates/crypto/Cargo.toml) does not enable v160.
The shared Lean adapter proof uses concrete leanVM recovery. It cannot
certify Rust dispatch until the wrapper exposes that variant.
