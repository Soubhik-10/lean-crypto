# 144-bit scheme verification

The normative scheme is [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs/blob/164608fbb6652e77625b1d024ab85a8c738d808e/formal/Scheme/Spec.lean). The [pins](../upstream.json) identify its revision and the matching leanVM beta.3 bindings. CI compares the scheme, SHAKE, Keccak and signature-model sources after accounting for the Lean import prefix. The standard signer keeps 1,024 top-tree leaves. Signatures contain 5,646 bytes and use 16 FORS trees and 36 WOTS chains with target sum 340.

## Current source certificate

The production sources at
[`1619000`](https://github.com/Soubhik-10/lean-crypto/commit/1619000a4c36fdde7af30a16dd6119e71ddb06a5)
passed the [complete source-verification gate](https://github.com/Soubhik-10/lean-crypto/actions/runs/48570014460)
on 10 December 2026. Its `sphincs-source-evidence` artifact records complete
source functional refinement and kernel checks for scalar (the AArch64
extraction), SSE2, AVX2, SSE2 with assembly hashing and AVX2 with assembly
hashing. All 14 production-source hashes match this checkout. The negative
controls reject skipped source work, injected assumptions, missing required
contracts and incorrect SIMD operations.

This certifies functional behavior under the documented translation and
library models. Cryptographic hardness, hash-query trace equivalence, side
channels, compiler/dependency machine code and CPU correctness remain outside
the certificate. The AVX2 alignment change does not make hardware alignment or
performance part of the Lean proof.

## Functional contracts and comparisons

The translated Rust key generator returns the specified public key for every 32-byte seed. The signing contracts cover key expansion, the big-endian 18-byte randomizer and its bounded search, the 16 FORS openings, and all three WOTS signatures and Merkle paths. The bounded signer returns the exact signature bytes or the corresponding randomizer or layer counter error. The default signer uses the release limit of 2^32 attempts.

The public verification contract covers every input slice, including malformed lengths and truncated authentication paths. Its component contracts cover both the scalar recovery loop and the grouped SSE2 and AVX2 Keccak schedules. These functional claims use the translated source and explicit library models.

`Implementation/Shake256.lean` proves that reads at any cursor yield the matching bytes from the SHAKE256 output, including across 136-byte rate boundaries. `RustCrypto/Hash/Secrets.lean` connects those reads to the translated Rust secret reader.

`Implementation/Axioms.lean` requires every
named theorem and checks transitive dependencies against Lean's standard
foundations. No `sorry`, new axioms or kernel bypass is used.

`native-kat` executes the pinned Lean statement's actual key generation, signer
and verifier. `implementation-kat` executes its component definitions. The Rust
exporters call production code and save outputs; `run_formal.py` requires every
manifest case to match. Both comparison executables must reject a wrong expectation in a CRLF fixture and a fixture with missing data. These comparisons are finite tests, not a
universal source-refinement proof.

The [source verification workflow](../../.github/workflows/sphincs-source.yml) checks the public contracts, the successful-signature roundtrip, their transitive assumptions, and deliberate source and proof mutations across five configurations. The workflow writes the beta.3 certificate after all five configurations pass. The formal VM workflow builds the proof at the pinned beta.3 revision.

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
