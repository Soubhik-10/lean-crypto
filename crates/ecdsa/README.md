# lean-ecdsa

Allocation-free, `no_std` key generation, signing and verification with in-house
P-384 and P-521 arithmetic and ECDSA. Both curve features are enabled
by default. Select one with `default-features = false` and `features = ["p384"]`
or `["p521"]`.

The opt-in `native-sha2` feature uses the crate's shared SHA-512 compression
for SHA-384 and SHA-512, including the RFC 6979 nonce digest. It supports either
curve independently. The default remains the `sha2` dependency. The native
backend follows [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf),
uses no heap allocation, and erases its buffered state and compression scratch
on drop. Digest debug output excludes the internal state.

| Module | Message hash | Prehash | Secret scalar | SEC1 key (compressed / uncompressed) | Raw signature |
| --- | --- | --- | --- | --- | --- |
| `p384` | SHA-384 | 48 bytes | 48 bytes | 49 / 97 bytes | 96 bytes |
| `p521` | SHA-512 | 64 bytes | 66 bytes | 67 / 133 bytes | 132 bytes |

`sign` and `verify` accept message bytes and hash them once. The separate
`sign_prehash` and `verify_prehash` functions accept an exact 48-byte SHA-384
or 64-byte SHA-512 digest. Callers generate the digest when using those functions.
The variable-length `RandomizedPrehashSigner` trait returns `signature::Error`
before drawing entropy for empty digests or digests of 2²⁹ bytes or more.

Keys use SEC1 encoding. Verification accepts compressed and uncompressed keys
and validates the point. Signatures use fixed-width, big-endian `r || s`.
Keep leading zero bytes, especially for P-521's 66-byte components. The
verification functions reject malformed and out-of-range encodings and accept
both valid values of `s`. Protocols requiring low-s must apply that rule separately.

Supply a cryptographic random generator for key generation and each signing
operation. Key generation samples private scalars by rejection. Signing mixes
caller entropy with the private scalar and message digest using RFC 6979.
No operating-system random source is enabled by this crate. Keep signing keys secret.

The crate implements field and scalar arithmetic, Jacobian point operations,
scalar multiplication, SEC1 codecs, and ECDSA. It uses Montgomery reduction
for the scalar orders and P-384 field, and Mersenne reduction for the P-521
field. SHA-2, RFC 6979, DER, RNG traits, constant-time selection, and zeroization
are supporting dependencies. Full curve crates are test and benchmark
references only. See the [ECDSA proofs](../../formal/Ecdsa/README.md) for
the arithmetic contracts and assumptions. The implementation has not been
independently audited.

Domain parameters come from [NIST SP 800-186, sections 3.2.1.4–5](https://nvlpubs.nist.gov/nistpubs/SpecialPublications/NIST.SP.800-186.pdf).
The ECDSA operations follow [FIPS 186-5](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.186-5.pdf).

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
The crate defines its key and signature types. The signing keys implement
`signature::RandomizedSigner` and `signature::hazmat::RandomizedPrehashSigner`.
Use `Signature::to_der` and `Signature::from_der` to convert to and from DER.
The free verification functions take raw `r || s` signatures. RNG traits come
from `rand_core` 0.10, re-exported as `lean_ecdsa::rand_core`.

See [benchmarks](../../benchmarks) for the operation comparison. It checks
cross-verification before timing. The `bench`, `bench-no-lto` and `bench-fat`
profiles select thin, disabled and fat link-time optimization respectively.
