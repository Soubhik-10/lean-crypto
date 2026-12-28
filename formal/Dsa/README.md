# DSA adapter proofs

Run `python3 scripts/check_dsa.py` from the repository root with Python 3.11+,
rustup's 1.97.1 toolchain and the Lean version in [lean-toolchain](../lean-toolchain).
The command uses locked Cargo dependencies and builds fresh Lean modules in
`formal/.cache/dsa-evidence/<run>/`. It needs no Mathlib checkout.

Each run saves the three MIR inputs, generated Lean bindings, audit log and
Cargo lockfile, including registry checksums and Git revisions. The versioned
`evidence.json` records toolchains, selected variants, hashes of source and
generated files, audit results and rejected controls. Only `passed: true`
indicates a completed check. The [workflow](../../.github/workflows/formal.yml)
uploads the diagnostics even on failure. Early setup errors can leave only
the job log. To replay, check out the run's revision, use the recorded
toolchains, compare the input hashes and lockfile, and rerun the command.
MIR embeds platform-specific paths, so compare generated bindings and audit
results across hosts.

Seven controls mutate the compiled trait methods. The translator must reject
a wrong scheme, swapped arguments, nonempty context, extra call, changed
control flow and a missing or duplicate method. Two isolated builds then
rename a required theorem and inject an assumption. Each must fail the
unmodified audit with the expected diagnostic. An import or syntax error
does not count as a successful control.

[The inventory](../../scripts/dsa_mir.py) marks the parameter sets required
in this checkout. Each required module proves five claims.

| Theorem | Claim |
| --- | --- |
| `layout` | Arithmetic for key and signature sizes in [FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf) or [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf) |
| `reject_other` | Reject the other supported signature widths within the same family. Both SHAKE-256 variants have 64-byte public keys, so the length cannot distinguish them. |
| `roundtrip` | For every message and context, successful deterministic and randomized signatures verify after exporting and importing the key under the stated backend contracts. |
| `traits` | Both scheme tags agree with the parameter set. Key derivation, signing and verification delegate unchanged, using an empty context. |
| `signer_verifies` | A successful trait signature verifies with the corresponding trait public key under the correctness hypothesis. |

## Native trait verification

[The composition proofs](Native/TraitComposition.lean) specialize the generated
methods for all five profiles. The native audit requires `ml44`, `ml65`,
`slh128s`, `slh256s` and `slh256f`. Each checks both scheme tags and
reimports the public bytes as the very key used by the trait verifier.
`Accepts` applies to every successful signature with the original message and
an empty context. The `digest` corollary gives pure-mode framing for a 32-byte
message, with no prehash identifier. A control changes the expected SHAKE-256
profile while keeping the same key width and requires Lean to reject it.

ML-DSA assumes deterministic primitive inputs and finite successful eta
and challenge prefixes as described in [the sampler model](Native/ML-DSA.md).
The resulting native codec accepts the first successful trial. The trait
propagates the error on exhaustion, so verification requires signing success.
SLH-DSA uses [checked construction](Native/SLH-DSA.md), including generated
keys. An unchecked key of the right length alone carries no verification
guarantee. The proof assumes at least 32-bit indexing, ordered scalar or
batched operations and agreement with the same SHAKE function. The scalar
and lane proofs supply these contracts under their documented primitive
assumptions. Both families rely on normal Rust execution and the trusted
MIR and source matchers.

## What connects to the Rust code

The checker compiles [the trait implementations](../../crates/crypto/src/dsa.rs)
with `--no-default-features --features ml-dsa,slh-dsa` in the dev profile.
It reads the 25 expanded methods in rustc MIR. The small, trusted translator
accepts only an enum return or a single direct call with the expected receiver,
arguments and normal return blocks. A promoted byte array must have length
zero. It emits `Dsa.Rust` for Lean to check against the family models.
A compiler output format change may require updating this translator.

Both families have handwritten interface models and normalized source and
manifest hashes. Changing a pin requires reviewing the model and its assumptions.
The hashes alone do not prove Rust-to-Lean equivalence.

For [ML-DSA](../../crates/ml-dsa/src/lib.rs), a second trusted
[MIR matcher](../../scripts/dsa_ml_wrapper.py) checks both parameter dispatches
and the normal-return paths in the public wrapper. It emits `Dsa.RustMlWrapper`
for [the refinement proofs](MlWrapper.lean). They cover prepared key access,
exact-width import and export, deterministic and randomized signing (owned
and caller-provided outputs), and verification. Invalid output or context
lengths skip the RNG. A valid randomized call requests 32 bytes once, and a
failed draw leaves the caller's output unchanged. The model distinguishes
failure origins even where Rust returns the same opaque error.

This translation trusts the matcher, rustc and the usual semantics of slice,
iterator, dereference and random-fill operations. The [grouped codec
proofs](MlPacking.lean) connect the native word operations to fixed-width
digits. `prepared_public` proves reimport consistency for canonical public
rows. [The signing loop](MlSigning.lean) derives
`SignContract` for an encoded-signature backend that selects the first
admissible candidate. It covers both randomizer modes, canonical output
and unchanged bytes on exhaustion. For ML-DSA-44 and ML-DSA-65,
[`public_roundtrip`](Native/MlRoundtrip.lean) derives verification after
reimport from the checked transforms, key expansion and successful signing
loop under SHAKE and sampler assumptions. The separate `native_verdict`
covers arbitrary signature bytes. See [the per-variant native scope](Native/ML-DSA.md).

| Methods | Modeled behavior |
| --- | --- |
| ML `from_seed`, `verifying_key`, `try_from`, `as_ref` | A 32-byte seed expands through the backend. The cached key matches its encoding. Import preserves every exact-width byte string and rejects other widths. |
| SLH `new`, `to_bytes`, `verifying_key`, both `try_from` and `as_ref` implementations | Raw keys and signatures are fixed-width byte vectors. The public key is the last two fields of the secret. Secret import checks length only. The signing-key Debug model omits all fields. |
| `sign_with_context`, `sign_randomized` | Pure framing, 255-byte context limit, encoding and returned errors. SLH requests exactly one seed width and skips the draw on an oversized context. ML models the mapped RNG result. |
| `verify_with_context` | Wrong lengths, failed decoding and oversized contexts return false. Accepted encodings delegate with the original message and context. |

## Assumptions and checks

The family model assumes the codecs, primitives, pure-mode framing and
specified randomizer behavior of its backend. The round-trip results assume
backend correctness on successful signing. For SLH-DSA, the
[native model](Native/README.md#shake-slh-dsa) discharges that premise
under its SHAKE and translation assumptions. It proves that successfully
prepared signing keys reproduce the ordinary signer's bytes and errors.
The Rust agreement tests in `crates/slh-dsa/tests/top_tree_cache.rs`
exercise the implementation. The SLH round trip requires generated keys
or equivalent intact encodings. The proofs do not establish the validity of an
arbitrary imported secret, cryptographic security, timing, zeroization,
RNG quality or mutable RNG state. They cover normal returns.

[Audit.lean](Audit.lean) requires the named theorems and checks the transitive
axioms of the shared and DSA declarations, including private helpers. The only
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For independent runtime evidence, run the existing vectors with
`cargo test --release --locked -p lean-crypto --no-default-features --features ml-dsa,slh-dsa --test dsa`.

The [native proof guide](Native/README.md) describes the additional source-linked
checks and algorithm models for the in-tree backends.
