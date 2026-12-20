# lean-ecdsa

Allocation-free, `no_std` key generation, signing and verification with in-house
P-384 and P-521 arithmetic and ECDSA. Both curve features are enabled
by default. Select one with `default-features = false` and `features = ["p384"]`
or `["p521"]`.

| Module | Message hash | Prehash | Secret scalar | SEC1 key (compressed / uncompressed) | Raw signature |
| --- | --- | --- | --- | --- | --- |
| `p384` | SHA-384 | 48 bytes | 48 bytes | 49 / 97 bytes | 96 bytes |
| `p521` | SHA-512 | 64 bytes | 66 bytes | 67 / 133 bytes | 132 bytes |

`sign` and `verify` accept message bytes and hash them once. The separate
`sign_prehash` and `verify_prehash` functions accept an exact 48-byte SHA-384
or 64-byte SHA-512 digest. Callers generate the digest when using those functions.

Keys use SEC1 encoding. Verification accepts compressed and uncompressed keys
and validates the point. Signatures use fixed-width, big-endian `r || s`.
Keep leading zero bytes, especially for P-521's 66-byte components. The
verification functions reject malformed and out-of-range encodings and accept
both valid values of `s`. Protocols requiring low-s must apply that rule separately.

Supply a cryptographic random generator for key generation and each signing
operation. Private scalars and signing nonces are sampled by rejection from
the curve's scalar range. No operating-system random source is enabled by this
crate. Keep signing keys secret.

The implementation owns field/scalar Montgomery arithmetic, Jacobian point
operations, scalar multiplication, SEC1 codecs and ECDSA. SHA-2, RNG traits,
constant-time selection and zeroization are supporting dependencies. Full curve
crates are test and benchmark references only. The new arithmetic has not been
formally verified or independently audited.

Domain parameters come from [NIST SP 800-186, sections 3.2.1.4–5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf).
Signing, verification and rejection sampling follow [FIPS 186-5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf).

```rust
# #[cfg(feature = "p384")]
fn round_trip(rng: &mut impl lean_ecdsa::rand_core::CryptoRng)
    -> Result<(), lean_ecdsa::Error>
{
    use lean_ecdsa::p384;
    let key = p384::key_gen(rng);
    let public_key = p384::VerifyingKey::from(&key).to_sec1_point(false);
    let message = b"approve operation";
    let signature = p384::sign(&key, message, rng)?;
    assert!(p384::verify(public_key.as_bytes(), message, &signature.to_bytes()));
    Ok(())
}
```

`p521` exposes the same functions. Transaction hashing and WebAuthn encoding
remain the caller's responsibility.

Run the tests with `cargo test -p lean-ecdsa --release --all-features`.
Key and signature types are defined here. RNG traits come from `rand_core`
0.10, re-exported as `lean_ecdsa::rand_core`.

The operation benchmark compares the in-house implementation with RustCrypto
using the same private key and messages. Verification includes SEC1 key parsing,
raw signature parsing and message hashing on both paths. Backend order alternates
between batches. Cross-verification is checked before collecting samples;
nonce generation differs, so signatures need not have identical bytes.

The workspace provides three benchmark profiles. Each uses optimization level
3 and one codegen unit; only link-time optimization changes.

| Profile | Link-time optimization |
| --- | --- |
| `bench` | Thin LTO |
| `bench-no-lto` | Disabled |
| `bench-fat` | Fat LTO |

Compile the reference comparisons without running them:

```sh
cargo bench -p lean-ecdsa --bench operations --all-features --locked --no-run
cargo bench -p lean-ecdsa --bench operations --all-features --locked --profile bench-no-lto --no-run
cargo bench -p lean-ecdsa --bench operations --all-features --locked --profile bench-fat --no-run
```

Use the same `RUSTFLAGS` for every implementation and profile. CPU-specific
builds can set `RUSTFLAGS="-C target-cpu=native"`; profile names do not select a
CPU. There are no comparison results for the in-house implementation yet.

Historical wrapper measurements with P-384 0.13.1 and P-521 0.13.3 on an AMD Ryzen 9
8940HX with Rust 1.97.1, Thin LTO and one
codegen unit are shown below. Each value is the median per operation from seven
batches of 32 operations in one process, without CPU pinning. Verification
includes SEC1 public-key parsing and message hashing. These are a local baseline.

| Curve | Key generation | Signing | Verification |
| --- | --- | --- | --- |
| P-384 | 896.20 µs | 992.53 µs | 1,798.46 µs |
| P-521 | 1,130.96 µs | 1,302.00 µs | 2,284.50 µs |
