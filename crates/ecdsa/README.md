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
references only. The new arithmetic has not been formally verified or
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

The operation benchmark compares the in-house implementation with RustCrypto
using the same private key and messages. Verification includes uncompressed
SEC1 parsing, raw signature parsing and message hashing on both paths. The
compressed-key case measures SEC1 parsing alone. Backend order alternates
between batches, and the benchmark checks cross-verification before timing.

The key reuse comparison verifies 1, 8, 64 and 256 distinct messages per key.
The raw path imports the uncompressed key for each message. The reuse path
imports it once inside each timed group. Both parse every signature and hash
each message. Compare the median and range in nanoseconds per message across
seven samples. The prehash comparison excludes key import, signature parsing
and hashing.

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
CPU.

### Local comparison

Rust 1.97.1 on x86-64, pinned to logical CPU 0 on an Intel Core i5-1340P.
Each cell is `lean-ecdsa / RustCrypto` in microseconds per operation, the median
of seven alternating batches of 32 operations. The pre-fix column uses commit
`0eaeeed` with the same benchmark harness. The RustCrypto references are
P-384 0.14.0 and P-521 0.14.1. These are host measurements.

| Curve | Operation | Pre-fix Thin LTO | Thin LTO | No LTO | Fat LTO |
| --- | --- | ---: | ---: | ---: | ---: |
| P-384 | key generation | 1065.3 / 579.6 | 860.5 / 805.0 | 671.5 / 624.7 | 793.2 / 846.7 |
| P-384 | signing | 1042.1 / 512.6 | 733.9 / 701.1 | 705.8 / 625.9 | 902.7 / 857.9 |
| P-384 | verification | 2166.5 / 580.2 | 484.5 / 609.6 | 572.8 / 606.7 | 775.2 / 908.0 |
| P-384 | compressed key parsing | 57.5 / 28.2 | 29.9 / 24.5 | 36.6 / 29.0 | 45.1 / 36.1 |
| P-521 | key generation | 2964.8 / 688.9 | 1047.6 / 710.5 | 1028.8 / 778.0 | 1248.8 / 933.4 |
| P-521 | signing | 2981.1 / 703.3 | 1136.7 / 814.3 | 1176.4 / 836.5 | 1526.6 / 925.9 |
| P-521 | verification | 6263.9 / 775.4 | 894.2 / 1029.7 | 1076.6 / 797.5 | 1401.1 / 1139.0 |
| P-521 | compressed key parsing | 216.8 / 29.7 | 58.8 / 32.1 | 30.0 / 17.8 | 39.8 / 23.4 |

Historical wrapper measurements with P-384 0.13.1 and P-521 0.13.3 on an AMD Ryzen 9
8940HX with Rust 1.97.1, Thin LTO and one
codegen unit are shown below. Each value is the median per operation from seven
batches of 32 operations in one process, without CPU pinning. Verification
includes SEC1 public-key parsing and message hashing. These are a local baseline.

| Curve | Key generation | Signing | Verification |
| --- | --- | --- | --- |
| P-384 | 896.20 µs | 992.53 µs | 1,798.46 µs |
| P-521 | 1,130.96 µs | 1,302.00 µs | 2,284.50 µs |


### Fixed-modulus evaluation

Measured on an Intel Core i5-1340P running Windows x86-64 with Rust 1.97.1.
The results compare the original base `2c9f3e8` with the pre-rebase
arithmetic at `c554d8d`.
The arithmetic probe uses nine batches per sample and reports nanoseconds
per operation. These are medians of three process runs. Each triplet is
multiply / square / invert.

| Modulus | Baseline | Generalized squaring | Width-limited scratch | Odd-power window |
| --- | ---: | ---: | ---: | ---: |
| P-384 field | 59 / 56 / 25,121 | 57 / 50 / 23,453 | 59 / 61 / 27,045 | 56 / 55 / 25,367 |
| P-384 order | 55 / 56 / 25,825 | 59 / 51 / 24,059 | 59 / 59 / 27,605 | 56 / 55 / 25,798 |
| P-521 field | 58 / 42 / 28,949 | 58 / 44 / 30,085 | 62 / 43 / 30,323 | 60 / 43 / 28,933 |
| P-521 order | 104 / 106 / 68,984 | 104 / 87 / 59,117 | 105 / 105 / 68,545 | 101 / 102 / 67,522 |

The generalized square uses the existing cross-term accumulation with
Montgomery reduction. It improved isolated squaring but increased P-521
end-to-end latency by roughly 4–15% in the first runs. Limiting the same
version to P-384 still increased median P-521 compressed decoding by 7%
across four paired runs. Inlining the shared product reduction retained
the original P-521 fixed frame sizes and brought the paired decoding
difference to 0.24%. The scratch and inversion experiments yielded mixed
end-to-end results. The retained change uses dedicated Montgomery squaring
at the six-limb P-384 width.

The final end-to-end comparison used four alternating process pairs, with
the existing benchmark's seven batches of 32 operations per process.
Times are medians in microseconds. The last column is the median of the
four paired percentage changes. Negative values indicate shorter latency.

| Curve | Operation | Baseline | P-384 square | Paired change |
| --- | --- | ---: | ---: | ---: |
| P-384 | Key generation | 413.09 | 387.37 | −6.89% |
| P-384 | Signing | 448.16 | 419.24 | −6.62% |
| P-384 | Verification | 362.16 | 342.56 | −5.35% |
| P-384 | Compressed decoding | 25.80 | 23.47 | −9.35% |
| P-521 | Key generation | 562.47 | 569.05 | +1.18% |
| P-521 | Signing | 646.10 | 646.67 | +0.51% |
| P-521 | Verification | 533.89 | 528.78 | −0.85% |
| P-521 | Compressed decoding | 21.39 | 21.51 | +0.24% |

All four P-384 operations improved in every final process pair. P-521
results varied in direction between pairs and serve as a control. In
single-codegen-unit assembly inspected separately, the six-limb square
frame grew from 424 to 440 bytes, including saved registers. The six-limb
multiply and public exponentiation frames remained 424 and 968 bytes. The
nine-limb frames remained 504, 536 and 1,432 bytes for multiply, square and
public exponentiation respectively. These are local frames. The operation
benchmark executable's x64 `.text` section grew by 1,200 bytes, including
the reference and benchmark code. Cortex-M was compile-checked.

```sh
cargo +1.97.1 test --locked -p lean-ecdsa --release --all-features --lib \
  fixed_moduli_timings -- --ignored --nocapture --test-threads=1
cargo +1.97.1 bench --locked -p lean-ecdsa --all-features \
  --profile release --bench operations
```
