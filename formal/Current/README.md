# 144-bit scheme verification

**Goal:** restore full all-input functional verification of the actual updated
Rust source, matching the previous implementation's source-refinement guarantee.
The checks below are completed intermediate evidence; they do not complete that goal.

The mathematical reference is `leanEthereum/leanVM` revision
`f0e952ad405402a2b092b39ba744c1efa8481ded`, recorded in
[`upstream.json`](../upstream.json). Its `Statement/LeanSphincs.lean` fixes
SHAKE256 secret derivation, compressed addresses, 36-byte messages, 28 FORS trees,
72 WOTS chains, target sum 142 and the 9,930-byte encoding. The last EthLib
SPHINCS specification describes the older 128-bit scheme.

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

The source proofs now connect the release's compressed addresses, single-node and
parent hashes, key expansion, signing randomizer, bounded WOTS search and
FORS leaf selection to the translated Rust. The Keccak bridge compares all
32 output bytes of the EthLib and leanVM hashes for every input. The public `key_gen_statement` proves byte-for-byte agreement for every
32-byte seed. It has been kernel-checked against all five production translations,
as have the bounded WOTS search and message digest contracts. Public signing,
verification and successful-signature roundtrip still require end-to-end proofs.
The VM workflow uses a later proof port and checks that the beta.2 inputs and
native verifier sources match before running it.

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
