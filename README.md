# lean-crypto

Rust implementations of leanSPHINCS, ML-DSA, SLH-DSA and ECDSA with
[Lean proofs](formal/README.md). Use the [shared signing API](crates/crypto)
or the individual crates linked below.

The default scheme is leanSPHINCS. Enable `ml-dsa` or `slh-dsa` for pure-mode
signatures. For ECDSA, enable `p384` or `p521` and pass a cryptographic RNG to
[`RandomizedSigner`](crates/crypto#ecdsa).

## Supported schemes

Sizes are in bytes. ECDSA public keys use compressed or uncompressed SEC1 encoding.

| Scheme | Security designation | Public key | Secret key / seed | Signature |
| --- | --- | ---: | ---: | ---: |
| [leanSPHINCS](crates/sphincs) | Experimental | 40 | 32-byte seed | 6,772 |
| [ML-DSA-44](crates/ml-dsa) | NIST category 2 | 1,312 | 32-byte seed | 2,420 |
| ML-DSA-65 | NIST category 3 | 1,952 | 32-byte seed | 3,309 |
| [SLH-DSA-SHAKE-128s](crates/slh-dsa) | NIST category 1 | 32 | 64 | 7,856 |
| SLH-DSA-SHAKE-256s | NIST category 5 | 64 | 128 | 29,792 |
| SLH-DSA-SHAKE-256f | NIST category 5 | 64 | 128 | 49,856 |
| [ECDSA P-384/SHA-384](crates/ecdsa) | 192-bit classical | 49 / 97 (SEC1) | 48 | 96 |
| ECDSA P-521/SHA-512 | 256-bit classical | 67 / 133 (SEC1) | 66 | 132 |

NIST categories and standardized sizes follow [FIPS 204](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=25)
and [FIPS 205](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.205.pdf#page=53).
Expanded ML-DSA secret keys occupy 2,560 or 4,032 bytes. ECDSA strengths
follow [NIST's comparable-strength table](https://csrc.nist.gov/csrc/media/projects/cryptographic-module-validation-program/documents/fips140-2/fips1402ig.pdf#page=126).

## leanSPHINCS signing and aggregation

Each seed allows **130,687 signing requests** across all devices.
Count repeated messages and failed requests toward that limit. See the
[signing safeguards](SIGNING.md) for key storage, caches and error handling.

Pass the 40-byte public key, exact 40-byte message and 6,772-byte signature
directly to [`Aggregator::add_signature`](crates/aggregation). The aggregator
checks each signature before adding it to a proof.

Store the protocol version and claims alongside the proof. The proof bytes
omit both. For protocol 13, reconstruct the expected claims independently
and call [`Verifier::verify`](crates/verifier). See the
[migration guide](crates/sphincs/MIGRATION.md) before importing archived records.

## Benchmarks

The [signature and hash comparison](benchmarks/SIGNATURES.md) covers key
generation, signing and verification for all eight profiles, plus Keccak-256,
SHAKE128 and SHAKE256. It measures the default build, fast Keccak alone,
shared SHAKE alone and both features together.

Run **Full crypto benchmarks** from the Actions tab for [all 16 combinations](benchmarks/SUITE.md#full-crypto-benchmarks)
of fast Keccak, assembly Keccak, shared SHAKE and native SHA-2.

## Development

The signing crates support `no_std` on Rust 1.90. Aggregation claims and the
independent verifier require `alloc`. Proof generation requires `std` and
uses Rust 1.97.1 in CI.

```sh
cargo test -p lean-sphincs --release --locked
cargo test --workspace --release --locked --all-features
cargo test --workspace --release --locked --no-default-features
cargo clippy --workspace --release --all-targets --all-features --locked -- -D warnings
cargo fmt --all --check
```

- [Differential tests](testing/README.md), [fuzzing](fuzz/README.md) and [benchmarks](benchmarks/README.md)
- [SHAKE streams](crates/shake) and [Keccak backends](crates/keccak)
- The [release workflow](.github/workflows/release.yml) publishes `lean-shake` and `lean-sphincs`.

## License

MIT OR Apache-2.0. The [test vectors](crates/sphincs/tests/vectors/README.md)
retain their original licenses and provenance.
