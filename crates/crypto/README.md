# lean-crypto

The `Signer` and `Verifier` traits support allocation-free signing and verification
with `no_std`. The default `sphincs` feature enables leanSPHINCS.

Enable `ml-dsa` for [ML-DSA](../ml-dsa/README.md) or `slh-dsa` for
[SLH-DSA](../slh-dsa/README.md). With these keys, the traits
use the original message bytes and an empty context. Use the family API for
hedged signing or a nonempty context.

## leanSPHINCS

Run the example to sign a message and verify that changing one byte invalidates
the signature.

```sh
cargo run --release -p lean-crypto --example lean_sphincs
```

`SigningKey::from_seed` borrows a uniformly random 32-byte secret seed and builds
the public tree once. Supply all 40 message bytes using the application encoding.
Count every request against the limit of 130,687 per seed across all devices,
including repeated requests and failures.

The tree alone takes about 40 KiB inside `SigningKey`. If the key lives on the
stack, allow additional stack space for construction and signing. Check the
peak stack usage on your target, especially on embedded devices.

Use `signer.verifying_key()` to get the cached public key or
`sphincs::VerifyingKey::from(public_key)` to import one. `key.as_ref()` borrows
its 40 encoded bytes. Both keys report `Scheme::LeanSphincs160` and the
signature is 6,772 bytes. `Scheme::LeanSphincs` remains reserved for historical
beta.3 records. See the [migration guide](../sphincs/MIGRATION.md).

Enable `asm-keccak` for assembly hashing. Disable default features to use
`Signer`, `Verifier` and `Scheme` without any dependencies.

## ECDSA

| Feature | Standalone key in `lean-ecdsa` | Shared scheme | Raw signature |
| --- | --- | --- | --- |
| `p384` | `p384::SigningKey` | `Scheme::EcdsaP384` | 96 bytes |
| `p521` | `p521::SigningKey` | `Scheme::EcdsaP521` | 132 bytes |

Enable either feature or both. The curve modules are available under
`lean_crypto::ecdsa`. Pass a borrowed key and a mutable cryptographic RNG
to `ecdsa::RandomizedSigner::new(&key, &mut rng)`. Each `Signer::sign`
call advances that RNG through the standalone signing function. The
adapter borrows the RNG exclusively and cannot be shared across threads.

Add `native-sha2` alongside `p384` or `p521` to use the in-tree SHA-384
or SHA-512 implementation. For example, `--no-default-features --features
p384,native-sha2` selects only P-384. The backend feature alone enables
neither ECDSA nor a curve. The default remains `sphincs`. Cargo unifies
features, so when recording measurements check the resolved `lean-ecdsa`
features with `cargo tree -p lean-crypto -e normal -f '{p} {f}'` using the
same target and flags. The presence of the `sha2` dependency alone does
not identify the selected hash. See [matched measurements](https://github.com/Soubhik-10/lean-crypto/issues/238)
and [HMAC and nonce composition](https://github.com/Soubhik-10/lean-crypto/issues/260).

The shared traits take original messages and raw `r || s` signatures.
`verifying_key()` returns an uncompressed SEC1 point. Both compressed and
uncompressed `EncodedPoint` values implement `Verifier`. For exact-width
digests, use the curve's separate `sign_prehash` and `verify_prehash` APIs.

## Adapter verification

The [160-v1 facade proofs](../../formal/V160/Facade.lean) connect the
translated trait methods to the scalar signer and verifier. The
[DSA checker](../../formal/Dsa/README.md) reads compiler MIR for all five
ML-DSA and SLH-DSA parameter sets. It checks the scheme tags, key derivation
and forwarding of the original message with an empty context. For the
SHAKE-128s interoperability case this includes all 32 digest bytes.
Successful signatures verify under the stated backend contracts.
SHAKE-256s and SHAKE-256f use distinct types despite equal public-key widths.
See the [interoperability tests](tests/dsa.rs), [ECDSA checks](#ecdsa-facade-checks)
and [remaining proof obligations](../../formal/README.md).

## Signature operation benchmarks

The local harness compares native ML-DSA-44/65 and SLH-DSA-SHAKE-128s/256s/256f
against benchmark-only RustCrypto releases. It checks that both implementations
produce the same encoded keys and deterministic and hedged signatures, and
cross-verifies the signatures before timing each parameter set.

```sh
cargo +1.97.1 bench --locked -p lean-crypto --no-default-features --features ml-dsa,slh-dsa --bench dsa
```

Use `-- --check` for the paired byte checks alone, or `-- --quick` for three
samples instead of nine. The three reproducible workloads use seeds of repeated
`07`, `09` and `2a` bytes, message lengths of 0, 32 and 1,024 bytes,
and context lengths of 0, 11 and 255 bytes. Both implementations consume the
same prescribed ChaCha20 streams for SLH-DSA key generation and hedged signing in both families.
Constructing the RNG, preparing the keys and obtaining input signatures takes
place outside the timed loops. Key generation includes reading its seed inputs
and dropping its output key. Both signing rows include signature encoding.

The CSV reports per-operation nanoseconds (median, minimum and maximum of
batch averages), the number of samples and operations per batch, and allocation
and reallocation call counts for each workload in a separate untimed pass.
Prepared verification and import-plus-verification both take raw signature bytes.
Sub-microsecond rows can include substantial timer and harness overhead. Record
the CPU model with `LEAN_DSA_BENCH_CPU` if the host cannot identify it and keep
the compiler, revision, features and flags alongside the CSV. Peak stack is a
separate measurement from allocation events and elapsed time. Hosted CodSpeed
runs measure fixed-input simulation and have their own workflow.

### Native baseline sample

The [quick-run CSV](../../benchmarks/data/dsa-native-2026-12-20.csv) records
three batches per operation from benchmark revision
`7e3f977cf20f43ae04677ded5af1244c5db67328`, based on native source
revision `2c9f3e8`. These measurements predate the borrowed ML-DSA prepared
key API and the SLH-DSA top-tree cache. The run used Rust 1.97.1 on
`x86_64-pc-windows-msvc`, an Intel Core i5-1340P, and the workspace bench
profile (thin LTO and one codegen unit). The run enabled only `ml-dsa`
and `slh-dsa`, used no custom Rust flags, and completed all paired checks.
The untimed allocation passes observed zero allocations and reallocations for
each of the three workloads in every operation. Whole-call peak stack was
unmeasured. The harness explicitly sizes its worker stack to hold the
expanded keys and encoded signatures used by the comparison.

### Historical adapter results

The following table was measured at revision `54e11a7` with external
RustCrypto family implementations (`ml-dsa 0.1.3` and `slh-dsa 0.2.0`).
These local observations used Rust 1.97.1 on x86_64-pc-windows-msvc,
Core i5-1340P, the workspace bench profile (thin LTO, one codegen unit)
and no custom Rust flags. Each entry is the median of seven batches in
microseconds per operation. ML-DSA uses 32 operations per batch and measures
key generation from a supplied seed. SLH-DSA uses one operation per batch
and includes seed generation from a seeded ChaCha20 RNG. Signing varies the
32-byte message and includes encoding. Verification checks a fixed valid
signature with a prepared public key. Both use an empty context. Timings are
host-specific.

| Parameter set | Key generation (us) | Deterministic signing (us) | Verification (us) |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 110.8 | 362.0 | 40.3 |
| ML-DSA-65 | 157.7 | 557.0 | 60.6 |
| SLH-DSA-SHAKE-256s | 178,996 | 1,454,496 | 1,584 |
| SLH-DSA-SHAKE-256f | 6,001 | 145,121 | 4,867 |
| SLH-DSA-SHAKE-128s | 117,232 | 928,992 | 1,127 |

## ECDSA facade checks

Run `python3 scripts/check_ecdsa_facade.py` with Rust 1.97.1 and the
repository's Lean toolchain. The [checker](../../scripts/check_ecdsa_facade.py)
checks backend-only selection and compiles each curve alone and both together
with defaults disabled, with and without the native backend. It
matches the runtime constructor, formatter and complete trait MIR blocks,
including the RNG borrow, error path and drop. The checker extracts the
scheme tags and SEC1 compression flag and interprets accepted call sequences
as state-passing functions. The [proofs](../../formal/Facade/Contracts.lean)
cover unchanged arguments, borrow failure without advancing the RNG,
backend failure, successive calls and successful verification conditional
on the standalone signing and verification contract. The
[signing proof](../../formal/Facade/Signing.lean) instantiates that
contract for both curves under the stated arithmetic and nonce assumptions.

The compiler, recognized MIR semantics, `RefCell`, formatting and the
standalone backend are trusted. Only normal returns are modeled. No timing,
entropy-quality or machine-code claim follows. The scheduled formal job
retains the MIR, generated definitions, audit and controls for changed
arguments, scheme selection, a missing theorem and an injected assumption.
