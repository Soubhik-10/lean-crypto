# Formal verification and conformance

The maintained target is leanSPHINCS beta.3: 36-byte public keys/messages,
5,646-byte signatures and the canonical scheme pinned in
[`upstream.json`](upstream.json). Start with the
[current verification guide](Current/README.md) for its contracts, executable
comparisons and reproduction commands.

## Production SPHINCS source verification

Production source
[`1619000`](https://github.com/Soubhik-10/lean-crypto/commit/1619000a4c36fdde7af30a16dd6119e71ddb06a5)
passed the [complete source gate](https://github.com/Soubhik-10/lean-crypto/actions/runs/48570014460).
The `sphincs-source-evidence` artifact binds the result to 14 production-source
hashes. It kernel-checks five configurations: scalar through AArch64 extraction,
SSE2, AVX2, SSE2 with assembly hashing and AVX2 with assembly hashing.

The claim is deterministic source functional refinement. Charon extracts the
actual Rust bodies; Aeneas translates them into Lean functions; source contracts
connect those functions to the pinned mathematical algorithms and library models.

| Covered behavior | Contract |
| --- | --- |
| Key generation | Every typed 32-byte seed produces the specified public-key bytes |
| Bounded and default signing | Exact signature bytes or the specified exhaustion error, including a zero attempt limit; public signing uses `2^32` attempts |
| Decoding and public verification | The specified verdict for every signature byte slice, including malformed lengths and encodings |
| Composition | Every successfully generated signature verifies against the corresponding generated key |
| Internal execution | Serialization, FORS/WOTS/tree/cache operations, complete scalar/SIMD hashing and observable error methods |

The dependency audit requires the principal contracts by name and allows only
Lean's standard foundations: `propext`, `Classical.choice` and `Quot.sound`.
Negative controls reject skipped source work, injected assumptions, missing
contracts and incorrect SIMD rotation/chi operations. Extraction or translation
success alone does not count as proof success.

## Trust boundary

The Lean kernel, pinned Charon/Aeneas translation and documented Rust
standard-library, Alloy Keccak, RustCrypto SHAKE256 and SIMD interface models
remain trusted. Their implementation machine code is outside the source proof.
The [formatting model](Runtime/README.md) makes error output observable;
the default standard-library `Error::source` body is not extracted.

The certificate does not establish concrete cryptographic hardness, transfer
of a security bound or hash-query trace equivalence, constant-time behavior,
side-channel resistance, compiler/CPU correctness or performance. Signing
exhaustion is covered as behavior; success for every seed/message is not promised.

## Directory layout

| Location | Purpose |
| --- | --- |
| [Current](Current/README.md) | Current scheme, source-certificate scope and executable comparisons |
| [RustCrypto](RustCrypto) | Translated-source contracts for key generation, signing, verification, serialization, hashing, FORS/WOTS, trees, formatting and composition |
| [RustCrypto/Audit](RustCrypto/Audit) | Required theorem inventory and transitive assumption audits |
| [Runtime](Runtime/README.md) | Observable Aeneas standard-library models |
| [Batching](Batching) | Pinned Keccak/constants helpers used by source proofs |
| [Implementation](Implementation) | Mathematical algorithm equivalences, SHAKE model and conformance executables |
| [Verifier](Verifier) | Separate aggregate VM and transport-model proofs |

Generated translations, fetched upstream sources, object files and evidence
belong in ignored caches. The [extractor pin](extractor.json) identifies Rust,
Charon, Aeneas, OCaml and Lean; [EthLib pins](ethlib.json) identify the Keccak
and byte-model dependencies. Updating any proof input requires a fresh gate.

## CI and reproduction

The [source workflow](../.github/workflows/sphincs-source.yml) builds the pinned
tools and models, extracts every production configuration, proves the source
contracts and saves evidence. Use that workflow for the complete command sequence.
The [current guide](Current/README.md#functional-contracts-and-comparisons)
also documents finite Rust-versus-Lean comparisons. Those tests complement the
universal source proofs; they do not replace them.

The [model workflow](../.github/workflows/formal.yml) separately checks pinned
scheme/implementation proofs, comparison executables and VM proofs. AI assistance
contributed to implementation and proofs; acceptance rests on the stated claims
and checked evidence.

## Aggregate verifier

Aggregation and the independent verifier use the pinned beta.3 protocol and
have their own mathematical models and finite conformance checks. They do not
have a complete Rust-source refinement certificate. The SPHINCS certificate
does not certify the prover, VM verifier, entire workspace or application.
See the [verifier guide](../crates/lean-verifier/README.md) for format and limits.

The [earlier verification walkthrough](docs/verification.md) is explicitly
historical: its parameter-specific examples and certificate describe the
retired scheme. Use the current guide and workflow for beta.3.
