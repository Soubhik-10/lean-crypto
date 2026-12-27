# Functional verification

The [supported schemes](../README.md#supported-schemes) are available through
the standalone crates and the [shared API](../crates/crypto/README.md).
This index describes the [daily checks](../.github/workflows/formal.yml).
See [#12](https://github.com/Soubhik-10/lean-crypto/issues/12) for the status of each scheme.

A Lean audit checks required declarations and their transitive assumptions.
The [coverage report](../.github/ci.md#rust-formal-verification-coverage)
counts each Rust definition with at least one linked property once. A property
can cover just one branch or target. Check the revision, job and evidence
before attributing a result to a release. [#239](https://github.com/Soubhik-10/lean-crypto/issues/239)
tracks the first scheduled publication of the new coverage artifacts.

## leanSPHINCS 160-v1

The crate root and `lean_sphincs::v160` expose one 160-v1 signer. The facade
reports `Scheme::LeanSphincs160`. The [migration guide](../crates/sphincs/MIGRATION.md)
reserves `Scheme::LeanSphincs` for historical beta.3 records.

| 160-v1 check | Scope |
| --- | --- |
| [Scalar AArch64](V160/README.md#what-the-kernel-checks) | Charon and Aeneas translate the Rust crate. The contracts relate key generation, cached and one-shot signing, both search errors and verification of arbitrary signature slices to the [pinned specification](V160/upstream.json) under the [runtime models](Runtime/README.md). |
| [Facade](V160/Facade.lean) | Translated trait methods reuse the scalar definitions. The checks cover scheme tags, key and message bytes, errors and verdicts. |
| [x86 search](V160/X86Search.lean) | The search model checks first-hit order, scalar tails and error priority assuming each lane computes the expected hash. |
| [Production features](V160/README.md#production-feature-boundaries) | Models of lane selection, search and [parallel signing](V160/README.md#parallel-cached-signing) assume hash, reader and scheduler contracts. Connecting the reader and mutable tree operations to signing remains in [#235](https://github.com/Soubhik-10/lean-crypto/issues/235). |
| [Four x86 fallback builds](V160/README.md#sse2-and-avx2-fallback-paths) | For SSE2 and AVX2, each with and without assembly, a trusted checker projects selected control flow and lane operations from Charon output. Lean relates these schedules to the scalar interface. Whole-crate x86 translation remains open in [#182](https://github.com/Soubhik-10/lean-crypto/issues/182). |

The [historical source job](../.github/workflows/sphincs-source.yml) uses the
144-bit sources, fixtures and proofs at `f751beeff890e55645951216a1cd095275e35cc3`.
Its scalar and four x86 results apply only to that snapshot.

## ML-DSA, SLH-DSA and ECDSA

These checks use trusted recognizers for selected Rust operations and the
compiler's mid-level intermediate representation (MIR). The [DSA trait proofs](Dsa/README.md)
check dispatch and empty-context forwarding. The [ECDSA facade](Facade/Contracts.lean)
also models the RNG borrow and error paths. The adapter round trips depend on
the respective backend contracts.

| Family | Checked properties | Remaining proof obligations |
| --- | --- | --- |
| [ML-DSA-44 and 65](Dsa/Native/ML-DSA.md) | Transform and polynomial identities, key reimport, retries, exhaustion, arbitrary-input verification and [verification after successful signing](Dsa/Native/ML-DSA.md#verification-after-signing) | The round trip assumes deterministic hash and sampler functions and successful finite sampling streams. It does not establish that a trial succeeds. |
| [SLH-DSA-SHAKE-128s, 256s and 256f](Dsa/Native/SLH-DSA.md) | Checked key import, scalar signing, public verification, [cached and caller-buffer signing](Dsa/Native/README.md#shake-slh-dsa) | [#233](https://github.com/Soubhik-10/lean-crypto/issues/233) tracks composition with two- and four-lane schedules. The resulting hash and lane assumptions depend on [#234](https://github.com/Soubhik-10/lean-crypto/issues/234). |
| [ECDSA P-384 and P-521](Ecdsa/README.md) | Indexed arithmetic, SEC1 import, raw and DER signatures, message and prehash verdicts, and [verification after successful signing](Ecdsa/Public.lean) | The proofs assume primality, group and coordinate laws, external codec and provider contracts, and a finite successful signing trace for the round trip. |

## Shared contracts and measurements

* [LeanCrypto](LeanCrypto/README.md) provides byte, codec, Merkle and
  [adapter](Adapters) models. [Native SHA-384/512](NativeSha2/README.md)
  covers compression, streaming and ECDSA digest selection with `native-sha2`.
* [SHAKE128/256](LeanCrypto/README.md#shake-streams) covers scalar streams
  and selected consumer calls. Production dispatch and the shared lane
  permutation remain in [#234](https://github.com/Soubhik-10/lean-crypto/issues/234).
  [Keccak-256](KeccakStream/README.md) covers arbitrary-length scalar input
  and an assembly wrapper under a block contract. [FastKeccak](FastKeccak/README.md)
  covers four short inputs and dispatch under CPU and OS assumptions.
* [Cleanup](Cleanup.md) tracks selected owned storage on normal returns,
  including returned errors. [#236](https://github.com/Soubhik-10/lean-crypto/issues/236)
  covers discarded signing output and [#237](https://github.com/Soubhik-10/lean-crypto/issues/237)
  covers moves and exceptional exits.

The [160-v1](../crates/keccak/benchmarks/linux.md#160-v1-operations), [DSA](../benchmarks/evm2/dsa/SIGNING_STACK.md)
and [ECDSA](../crates/ecdsa/README.md#local-comparison) measurements apply to
the recorded builds and hosts. Stack probes and timing runs can select
different backends. [#238](https://github.com/Soubhik-10/lean-crypto/issues/238)
tracks comparisons with matched builds.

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
