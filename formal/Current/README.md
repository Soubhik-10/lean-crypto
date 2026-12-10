# 144-bit scheme verification

The normative scheme is [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean). The [pins](../upstream.json) identify its revision and the matching leanVM beta.3 bindings. CI compares the scheme, SHAKE, Keccak and signature-model sources after accounting for the Lean import prefix. The standard signer keeps 1,024 top-tree leaves. Signatures contain 5,646 bytes and use 16 FORS trees and 36 WOTS chains with target sum 340.

This package kernel-checks the selected algorithm equalities in
`Implementation/Algorithms.lean` against that statement: layer indices,
step-major chain scheduling, least-counter search, bounded exhaustion and the
complete WOTS signer description. `Implementation/Shake256.lean` models SHAKE
updates as byte concatenation and finalization as a reader at offset zero. It
proves arbitrary reads fill the requested slice of the pinned SHAKE256 output,
including across 136-byte rate boundaries. The 18-byte and 32-byte reads agree
with `expandKey`, and each 18-byte WOTS or FORS read agrees with the corresponding
entry of `secrets`. `RustCrypto/Hash/Secrets.lean` connects the translated `HashContext::secrets`
and `SecretReader::take` bodies to this interface. Its digest theorem assumes
the specified address bytes and the cursor for the selected secret.
`RustCrypto/Signing/Bytes.lean` proves the complete translated key expansion
for every 32-byte secret seed and the 128-byte randomizer preimage. The pinned `sha3` 0.11.0 implementation absorbs with suffix `0x1f`
and emits each 136-byte block in little-endian lane order. Its `digest` 0.11.3
reader retains unused bytes between calls through `block-buffer` 0.12.1.

`Implementation/Axioms.lean` requires every
named theorem and checks transitive dependencies against Lean's standard
foundations. No `sorry`, new axioms or kernel bypass is used.

`native-kat` executes the pinned Lean statement's actual key generation, signer
and verifier. `implementation-kat` executes its component definitions. The Rust
exporters call production code and save outputs; `run_formal.py` requires every
manifest case to match. Negative controls deliberately corrupt outputs and must
fail both comparison executables. These comparisons are finite tests, not a
universal source-refinement proof.

The [source verification workflow](../../.github/workflows/sphincs-source.yml) requires all-input proofs of the translated key generator, bounded and default signing, verification for every signature length, and successful roundtrip in all five configurations. The complete beta.3 source proof is pending. The formal VM workflow builds the proof at the pinned beta.3 revision.

With the exact upstream source available at `formal/.cache/leanVM`:

```sh
cd formal/Current
lake build
lake env lean --run ../Implementation/Axioms.lean
cd ../..
export FORMAL_CASES_DIR="$PWD/formal/.cache/current-cases"
cargo test -p lean-sphincs --release --test formal_conformance -- --ignored
cargo test -p lean-sphincs --release --lib wots::formal::export_lean_components -- --ignored --exact
python3 scripts/run_formal.py formal/Current/.lake/build/bin/native-kat "$FORMAL_CASES_DIR" \
  --component-binary formal/Current/.lake/build/bin/implementation-kat --log formal/.cache/current.log
python3 scripts/check_formal_rejection.py formal/Current/.lake/build/bin/native-kat "$FORMAL_CASES_DIR" \
  --component-binary formal/Current/.lake/build/bin/implementation-kat --log-directory formal/.cache/current-rejection
```

Use a fresh corpus directory for every CPU/backend configuration. The optional
`FORMAL_CASES` (1–16) and nonzero `FORMAL_SEED` control generated cases; all runs
also include the independent valid known answer and 21 rejection fixtures.
