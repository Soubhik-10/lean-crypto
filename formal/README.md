# Functional verification

The [daily workflow](../.github/workflows/formal.yml) checks Lean declarations,
their transitive assumptions and the associated Rust source or compiler output.
The [coverage report](../.github/ci.md#rust-formal-verification-coverage) counts a
Rust definition once if it has a linked property. That property may cover only
one branch or target. Check the run revision and assumptions for each result.

## leanSPHINCS

The [source workflow](../.github/workflows/sphincs-source.yml) translates the
scalar AArch64 build with Charon and Aeneas. The [proofs](V160/README.md)
relate key generation, cached and one-shot signing, search errors and
verification of arbitrary signature slices to the [pinned specification](V160/upstream.json)
under the [runtime models](Runtime/README.md). The [adapter](V160/Facade.lean)
checks scheme tags, key and message bytes, errors and verdicts.

The [x86 checks](V160/README.md#sse2-and-avx2-fallback-paths) cover selected
SSE2 and AVX2 schedules with and without assembly. They assume a trusted
projection of control flow and lane operations. [Parallel signing](V160/README.md#parallel-cached-signing)
depends on the hash, reader and scheduler contracts.

## ML-DSA, SLH-DSA and ECDSA

The [DSA adapters](Dsa/README.md) check dispatch and empty-context forwarding.
The [ECDSA adapter](Facade/Contracts.lean) also models RNG borrowing and errors.
These checks rely on recognizers for selected Rust operations and compiler MIR.

| Scheme | Checked properties | Assumptions and limits |
| --- | --- | --- |
| [ML-DSA-44 and 65](Dsa/Native/ML-DSA.md) | Transform and polynomial identities, key reimport, retries, exhaustion, arbitrary-input verification and verification after successful signing | Deterministic hashes and samplers, finite successful sampling streams. Trial success is conditional. |
| [SLH-DSA-SHAKE-128s, 256s and 256f](Dsa/Native/SLH-DSA.md) | Checked key import, scalar signing, cached and caller-buffer signing, verification and lane schedules | Hash contracts and agreement between packed lanes and scalar permutations. |
| [ECDSA P-384 and P-521](Ecdsa/README.md) | Indexed arithmetic, SEC1 import, raw and DER signatures, message and prehash verdicts, verification after successful signing | Primality, group and coordinate laws, codec and provider contracts, finite successful signing traces. |

## Shared contracts

- [LeanCrypto](LeanCrypto/README.md) defines byte, codec, Merkle and [adapter](Adapters) models.
- [Native SHA-384/512](NativeSha2/README.md) covers compression, streaming and ECDSA digest selection with `native-sha2`.
- [SHAKE128/256](LeanCrypto/README.md#shake-streams) covers scalar streams, lane operations and selected consumers.
- [Keccak-256](KeccakStream/README.md) covers arbitrary-length scalar input and the assembly wrapper under a block contract. [FastKeccak](FastKeccak/README.md) covers short inputs and dispatch under CPU and OS assumptions.
- [Cleanup](Cleanup.md) describes which owned values are cleared on return and unwind.

## Aggregate verifier

The [verifier pin](../crates/verifier/reference.json) selects the VM sources,
Lean models and fixture drivers for `bindings-v0.26.0`. The [axiom audit](Verifier/Axioms.lean)
requires `LeanVM.knowledgeSoundness_holds_vcv` and `LeanVM.completeness_holds_vcv`
from `formal/Proofs/lean_vm`. It checks their transitive dependencies against
`propext`, `Classical.choice` and `Quot.sound`.

The [conformance check](../scripts/check_verifier_conformance.py) compares the
Rust VM verifier and the pinned Lean executable on the same proof bytes.
Both must accept the honest fixtures and agree on each recorded verdict.
These results apply to the selected VM profile. The outer aggregate claim
encoding and Rust implementation still require separate source proofs.
