# lean-crypto

Rust crates for signing and verifying leanSPHINCS, ML-DSA, SLH-DSA and ECDSA
signatures, with support for aggregating leanSPHINCS signatures into proofs.

| Crate | Purpose |
| --- | --- |
| [lean-crypto](crates/crypto) | Shared traits for leanSPHINCS, ML-DSA, SLH-DSA and optional ECDSA adapters |
| [lean-ml-dsa](crates/ml-dsa) | Pure ML-DSA-44 and ML-DSA-65 |
| [lean-slh-dsa](crates/slh-dsa) | Pure SLH-DSA-SHAKE-128s, 256s and 256f |
| [lean-sphincs](crates/sphincs) | Allocation-free key generation, deterministic signing and verification |
| [lean-shake](crates/shake) | Opt-in shared SHAKE128 and SHAKE256 streams |
| [lean-ecdsa](crates/ecdsa) | P-384/SHA-384 and P-521/SHA-512 key generation, signing and verification |
| [lean-aggregation](crates/aggregation) | Check 160-v1 signatures, merge proofs and retain selected claims |
| [lean-verifier](crates/verifier) | Verify protocol 13 proofs against independently supplied claims |

## Supported schemes

Sizes are raw encoded bytes. A seed is the secret input accepted by the signing API.

| Scheme | Security designation | Public key | Secret key / seed | Signature |
| --- | --- | ---: | ---: | ---: |
| [leanSPHINCS 160-v1](crates/sphincs) | 160-v1 profile | 40 | 32-byte seed | 6,772 |
| [ML-DSA-44](crates/ml-dsa) | NIST category 2 | 1,312 | 32-byte seed | 2,420 |
| ML-DSA-65 | NIST category 3 | 1,952 | 32-byte seed | 3,309 |
| [SLH-DSA-SHAKE-128s](crates/slh-dsa) | NIST category 1 | 32 | 64 | 7,856 |
| SLH-DSA-SHAKE-256s | NIST category 5 | 64 | 128 | 29,792 |
| SLH-DSA-SHAKE-256f | NIST category 5 | 64 | 128 | 49,856 |
| [ECDSA P-384/SHA-384](crates/ecdsa) | 192-bit classical | 49 / 97 (SEC1) | 48 | 96 |
| ECDSA P-521/SHA-512 | 256-bit classical | 67 / 133 (SEC1) | 66 | 132 |

NIST categories and standardized sizes follow [FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=25)
and [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53).
Expanded ML-DSA secret keys occupy 2,560 or 4,032 bytes. Both ML-DSA variants take 32-byte seeds.
The shared signing API enables ML-DSA and SLH-DSA with its optional
`ml-dsa` and `slh-dsa` features. Both use pure mode. For ECDSA, select
`p384` or `p521` independently and supply a cryptographic RNG to
[`RandomizedSigner`](crates/crypto#ecdsa).
ECDSA public-key sizes list compressed / uncompressed SEC1 encodings; the
classical security designations follow [NIST's comparable-strength table](https://csrc.nist.gov/csrc/media/projects/cryptographic-module-validation-program/documents/fips140-2/fips1402ig.pdf#page=126).

## leanSPHINCS signing and aggregation

The [signing API](crates/sphincs/README.md) and `lean_sphincs::v160` expose
the same 160-v1 implementation. The shared API reports `Scheme::LeanSphincs160`.
Each seed allows **130,687 signing requests** across all devices.
Count repeated messages and failed requests toward that limit.

Pass the 40-byte public key, exact 40-byte message and 6,772-byte signature
directly to [`Aggregator::add_signature`](crates/aggregation). The aggregator
checks each signature before adding it to a proof.

Store the protocol version and claims alongside the proof. The proof bytes
omit both. For protocol 13, reconstruct the expected claims independently
and call [`Verifier::verify`](crates/verifier). Older proofs require the
matching historical verifier and program. See the [migration guide](crates/sphincs/MIGRATION.md)
before rotating keys or importing archived records.

All crates support `no_std` on Rust 1.90. Aggregation claims and the independent
verifier require `alloc`. Proof generation requires `std` and uses Rust 1.97.1 in CI.

## ECDSA

`lean-ecdsa` supports P-384 with SHA-384 and P-521 with SHA-512. Their prehash
inputs are 48 and 64 bytes; raw `r || s` signatures are 96 and 132 bytes.
Curve arithmetic and ECDSA are implemented in-house; SHA-2 remains a supporting
dependency. Full curve implementations are dev-only references.
Both accept compressed or uncompressed SEC1 public keys. See the
[ECDSA guide](crates/ecdsa) for encoding sizes and the reference benchmark setup.

See [signing safeguards](SIGNING.md) for key ownership, public caches,
failure behavior and the limits of the implementation checks.

## Benchmarks

The [160-v1 Keccak experiment](crates/keccak/README.md) includes current-profile
end-to-end measurements and raw data. The [historical benchmark report](benchmarks/README.md)
retains results for retired profiles; those timings do not describe the current signer.
The [ECDSA benchmarks](crates/ecdsa/README.md) compare the native curves with RustCrypto.

## Development

```sh
cargo test -p lean-sphincs --release --locked
cargo test --workspace --release --locked --all-features
cargo test --workspace --release --locked --no-default-features
cargo clippy --workspace --release --all-targets --all-features --locked -- -D warnings
cargo fmt --all --check
```

- [Differential tests](testing/README.md) and [fuzzing](fuzz/README.md)
- [Functional verification](formal/README.md) records current contract coverage and remaining obligations.
- The [release workflow](.github/workflows/release.yml) publishes only `lean-sphincs`.

## License

MIT OR Apache-2.0. The [test vectors](crates/sphincs/tests/vectors/README.md)
retain their original licenses and provenance.
