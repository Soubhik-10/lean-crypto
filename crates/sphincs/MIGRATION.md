# Moving signing to 160-v1

This is a breaking change for callers of the old crate root. Both the root
and `lean_sphincs::v160` now expose the same 160-v1 implementation. The
`v160` feature remains accepted for compatibility. No feature selects the
old standalone signer. Inventory external key stores, hardware signers and
archived transactions before upgrading.

| Property | Historical beta.3 | Standalone 160-v1 |
| --- | --- | --- |
| Public key and exact message, each | 36 bytes | 40 bytes |
| Serialized signature | 5,646 bytes | 6,772 bytes |
| Secret seed | 32 bytes | 32 bytes |
| Limit per seed | 340,000 distinct messages | 130,687 requests across all devices, including repeats and failures |
| Shared API | `Scheme::LeanSphincs` (reserved) | `Scheme::LeanSphincs160` |
| Aggregate protocol | beta.3 | No compatible aggregate format in this checkout |

## Inventory and compatibility decisions

| Surface | Migration requirement |
| --- | --- |
| [Root types](src/lib.rs), [160-v1 types](src/v160/mod.rs), [public type checks](../../testing/public-types/src/lib.rs) | Use the 40-byte types for standalone signatures. Use the aggregation crate's own 36-byte types for beta.3 claims. |
| [Facade](../crypto/src/sphincs.rs), [example](../crypto/examples/lean_sphincs.rs), [trait tests](../crypto/tests/sphincs.rs) | Select the record format by its scheme identifier. The shared signer and verifier both return `Scheme::LeanSphincs160`. |
| [Aggregate claims](../aggregation/src/claims.rs) and [prover](../aggregation/src/prover.rs) | Admission uses the pinned beta.3 backend. Producers that still sign for this protocol must retain a compatible beta.3 signer separately. A standalone 160-v1 signature cannot enter a beta.3 proof. |
| [Native verifier](../verifier/src/lib.rs) and [claims](../verifier/src/claims.rs) | Keep historical proof verification and its program identity available independently of new signing. A different aggregate protocol needs its own version, fixtures and verifier. |
| [Known answers](tests/vectors), [differential cases](../../testing/src/cases.rs), [fuzz targets](../../fuzz/fuzz_targets), [seed generation](../../scripts/seed_fuzz.sh) | Retain historical fixture provenance and replay metadata. Separate corpora by profile. A 160-v1 wire case starts with 80 key and message bytes, compared with 72 for beta.3. Exercise wrong-profile rejection in both directions. |
| [Native matrix](../../benchmarks/evm2/matrix.rs), [CodSpeed](../../benchmarks/evm2/codspeed.rs), [160-v1 timings](benches/keccak_backend.rs) | Keep published rows tied to the measured format. Establish new baselines under separate names, including cached signing. |
| [160-v1 proofs](../../formal/V160/README.md), [source CI](../../.github/workflows/sphincs-source.yml) | Nightly historical checks use the pre-migration revision `f751beef`. Only fresh checks on the migrated source can establish 160-v1 coverage. |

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
4. Before releasing, verify both the standalone and shared entry
   points on the supported targets. Require fresh source evidence for key
   construction, signing errors, successful round trips and arbitrary-slice
   verification, including x86 and facade dispatch. Check the evidence against
   the old certificate by target. Scalar AArch64 evidence alone cannot replace
   the x86 runs. Treat optional hash backends and parallel scheduling separately.
5. Replay historical keys, signatures and aggregate proofs before and after
   the switch. Keep compatible readers available. For standalone beta.3
   replay, the last pre-migration checkout is
   `f751beeff890e55645951216a1cd095275e35cc3`.
