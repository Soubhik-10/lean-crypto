# Moving signing to 160-v1

**Proposed migration policy.** Keep the current root API and aggregate protocol
stable until the replacement API, proof runs and downstream migration are
ready. A change of signing profile is a breaking release. This inventory
covers in-tree uses at `bc51cd4`. External key stores, hardware signers and
archived transactions require an inventory by their operators.

| Property | Current root API | Opt-in `lean_sphincs::v160` |
| --- | --- | --- |
| Public key and exact message, each | 36 bytes | 40 bytes |
| Serialized signature | 5,646 bytes | 6,772 bytes |
| Secret seed | 32 bytes | 32 bytes |
| Limit per seed | 340,000 distinct messages | 130,687 requests across all devices, including repeats and failures |
| Shared API | `sphincs`, `Scheme::LeanSphincs` | Separate scheme and feature required |
| Aggregate protocol | beta.3 | No compatible aggregate format in this checkout |

## Inventory and compatibility decisions

| Surface | Migration requirement |
| --- | --- |
| [Root types](src/lib.rs), [160-v1 types](src/v160/mod.rs), [public type checks](../../testing/public-types/src/lib.rs) | Preserve the old widths under a named compatibility API before changing defaults. Add independent type checks for both profiles. |
| [Facade](../crypto/src/sphincs.rs), [example](../crypto/examples/lean_sphincs.rs), [trait tests](../crypto/tests/sphincs.rs) | Reserve the existing scheme identity for 144-bit records. Add a distinct identifier and explicit selection for 160-v1. A build feature must never change the meaning of an existing tag. |
| [Aggregate claims](../aggregation/src/claims.rs) and [prover](../aggregation/src/prover.rs) | Preserve the beta.3 claim ordering, 36-byte types, signature parser and child proof format. Decouple these callers from changing root aliases. Keep old signing available while supported producers still require new beta.3 signatures. |
| [Native verifier](../verifier/src/lib.rs) and [claims](../verifier/src/claims.rs) | Keep historical proof verification and its program identity available independently of new signing. A different aggregate protocol needs its own version, fixtures and verifier. |
| [Known answers](tests/vectors), [differential cases](../../testing/src/cases.rs), [fuzz targets](../../fuzz/fuzz_targets), [seed generation](../../scripts/seed_fuzz.sh) | Retain historical fixture provenance and replay metadata. Separate corpora by profile. A 160-v1 wire case starts with 80 key and message bytes, compared with 72 for beta.3. Exercise wrong-profile rejection in both directions. |
| [Native matrix](../../benchmarks/evm2/matrix.rs), [CodSpeed](../../benchmarks/evm2/codspeed.rs), [160-v1 timings](benches/keccak_backend.rs) | Keep published rows tied to the measured format. Establish new baselines under separate names, including cached signing. |
| [Current proofs](../../formal/Current/README.md), [160-v1 proofs](../../formal/V160/README.md), [source CI](../../.github/workflows/sphincs-source.yml) | Retain separate reference pins, translated Rust inputs and certificates. Record exactly which configurations and contracts each replacement run covers. |

## Cutover

1. Version each stored key, message, signature and aggregate record by the
   originating protocol. For old records without tags, require an identified
   historical format from the surrounding protocol. Reject ambiguous records.
   Keep archived bytes unchanged and route them to the matching verifier.
2. Generate fresh 160-v1 signing keys and register their public keys separately.
   Discard stale prepared signing state on rotation. Have the application
   provide all 40 message bytes under its versioned encoding. The algorithm
   supplies the `leanSPHINCS:160-v1` frame. Do not pad, truncate or relabel
   existing digests or signatures.
3. Reserve a request against a durable per-seed counter **before** each signing
   attempt, including cached signing and retries after errors. Coordinate
   devices or partition the budget in advance. Stop on exhaustion or loss of
   reliable accounting. Restoring a backup must not roll back this counter.
4. Before changing defaults, verify both the standalone and shared entry
   points on the supported targets. Require fresh source evidence for key
   construction, signing errors, successful round trips and arbitrary-slice
   verification, including x86 and facade dispatch. Check the evidence against
   the old certificate by target. Scalar AArch64 evidence alone cannot replace
   the x86 runs. Treat optional hash backends and parallel scheduling separately.
5. Switch examples, release tests and new performance campaigns together in
   the breaking release. Replay historical keys, signatures and aggregate
   proofs before and after the switch. Keep rollback readers available.
   Retire obsolete signing and proof paths only after the remaining beta.3
   producers have migrated and their verification fixtures still pass.
