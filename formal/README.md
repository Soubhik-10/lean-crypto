# Functional verification

| Location | Scope |
| --- | --- |
| [LeanCrypto](LeanCrypto/README.md) | Reusable bytes, codecs, hash/XOF, Merkle, adapter and assumption-audit contracts |
| [Adapters](Adapters) | Conditional 160-v1 and ML-DSA adapter models and the SHA-384/512 reference |
| [Dsa](Dsa/README.md) | ML-DSA-44/65 and SLH-DSA-SHAKE-128s/256s/256f models, compiler-derived signing-trait delegation and [native contracts](Dsa/Native/README.md) |
| [Ecdsa](Ecdsa/README.md) and [Facade](Facade/Contracts.lean) | P-384 and P-521 arithmetic and wrapper contracts, dispatch and RNG forwarding |
| [NativeSha2](NativeSha2/README.md), [SharedShake](LeanCrypto/README.md#shake-streams) and [FastKeccak](FastKeccak/README.md) | Separate checks for SHA-384/512, SHAKE streams and four-lane Keccak |
| [Cleanup](Cleanup.md) | Owned signing and hash buffers, drop order, borrowed inputs and uncovered copies |
| [KeccakStream](KeccakStream/README.md) | Arbitrary-length Keccak-256 and the assembly wrapper under a complete-block contract |
| [V160](V160/README.md) | Translated scalar key generation, signing and verification, plus models of parallel signing and x86 search |
| [Runtime](Runtime/README.md) | Explicit standard-library interface models used by source proofs |
| [Verifier](Verifier) | Separately pinned aggregate VM proof audit |

## Standalone signing

The crate root and `lean_sphincs::v160` expose the same 160-v1 implementation.
The [source workflow](../.github/workflows/sphincs-source.yml) extracts scalar
AArch64 Rust, checks the translation against [pinned inputs](V160/upstream.json)
and checks the Lean contracts, required theorems and transitive assumptions.
Negative controls change a translated parameter, remove a theorem and inject
an assumption. See the [160-v1 guide](V160/README.md) for the exact scope
of the separate x86 search and parallel signing checks.

The [nightly workflow](../.github/workflows/formal.yml) checks the historical
144-bit implementation at `f751beeff890e55645951216a1cd095275e35cc3` with its
own sources, fixtures and proof inputs. Its five configurations cover scalar,
SSE2 and AVX2, including the two x86 assembly variants. Their evidence applies
only to that snapshot. Full x86 source refinement for 160-v1 remains open.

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
