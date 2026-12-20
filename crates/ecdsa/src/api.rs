//! Shared ECDSA and SEC1 operations for the two prime-order NIST curves.

use crate::{
    arithmetic::Uint,
    point::{Curve, Point},
};
use core::fmt;
use der::{Encode, SliceWriter, asn1::UintRef};
use signature::{Error, rand_core::CryptoRng};
use subtle::ConditionallySelectable;
use zeroize::Zeroize;

/// A private scalar whose owned storage is erased when it leaves scope.
pub(crate) struct Secret<const N: usize>(pub(crate) Uint<N>);

impl<const N: usize> Drop for Secret<N> {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

impl<const N: usize> fmt::Debug for Secret<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Secret([REDACTED])")
    }
}

/// Parse public domain constants at compile time, most-significant digit first.
pub(crate) const fn uint<const N: usize>(hex: &str) -> Uint<N> {
    let text = hex.as_bytes();
    let mut result = [0; N];
    let mut i = 0;
    while i < text.len() {
        let c = text[text.len() - 1 - i];
        let digit = match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("invalid domain parameter"),
        };
        assert!(i / 16 < N);
        result[i / 16] |= (digit as u64) << ((i % 16) * 4);
        i += 1;
    }
    Uint(result)
}

pub(crate) fn valid_scalar<const N: usize>(x: &Uint<N>, curve: &Curve<N>) -> bool {
    bool::from(!x.ct_eq(&Uint::ZERO) & x.ct_lt(&curve.order.modulus))
}

/// Inputs used here (digests and field coordinates) are less than twice n.
fn reduce_once<const N: usize>(x: Uint<N>, modulus: Uint<N>) -> Uint<N> {
    let mut reduced = Uint::ZERO;
    let mut borrow = false;
    for i in 0..N {
        let (limb, b1) = x.0[i].overflowing_sub(modulus.0[i]);
        let (limb, b2) = limb.overflowing_sub(u64::from(borrow));
        reduced.0[i] = limb;
        borrow = b1 | b2;
    }
    Uint::conditional_select(&reduced, &x, subtle::Choice::from(u8::from(borrow)))
}

/// DER-encoded ECDSA signature bytes, stored inline.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DerSignature {
    // Two 66-byte integers, up to two sign octets, and seven header octets.
    bytes: [u8; 141],
    len: usize,
}

impl DerSignature {
    pub(crate) fn new(r: &[u8], s: &[u8]) -> Self {
        let r = UintRef::new(r).expect("bounded ECDSA integer");
        let s = UintRef::new(s).expect("bounded ECDSA integer");
        let content_len = (r.encoded_len().expect("bounded ECDSA integer")
            + s.encoded_len().expect("bounded ECDSA integer"))
        .expect("bounded ECDSA sequence");
        let mut bytes = [0; 141];
        let mut writer = SliceWriter::new(&mut bytes);
        writer
            .sequence(content_len, |writer| {
                r.encode(writer)?;
                s.encode(writer)
            })
            .expect("buffer fits either ECDSA curve");
        let len = writer.finish().expect("complete DER signature").len();
        Self { bytes, len }
    }

    /// Borrows the complete DER encoding.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl AsRef<[u8]> for DerSignature {
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

/// FIPS 186-5 A.2.2 rejection sampling, discarding unused high bits.
pub(crate) fn random_scalar<const N: usize>(
    curve: &Curve<N>,
    rng: &mut impl CryptoRng,
) -> Secret<N> {
    loop {
        let mut bytes = [0u8; 72];
        rng.fill_bytes(&mut bytes[..curve.bytes]);
        bytes[0] &= 0xff >> (curve.bytes * 8 - curve.bits);
        let candidate = Secret(Uint::from_be_bytes(&bytes[..curve.bytes]));
        bytes.zeroize();
        if valid_scalar(&candidate.0, curve) {
            return candidate;
        }
    }
}

/// FIPS 186-5 bits2int. The fixed-width message APIs provide shorter digests.
fn digest_scalar<const N: usize>(curve: &Curve<N>, digest: &[u8]) -> Uint<N> {
    let digest = &digest[..digest.len().min(curve.bytes)];
    let mut value: Uint<N> = Uint::from_be_bytes(digest);
    let shift = (digest.len() * 8).saturating_sub(curve.bits);
    if shift != 0 {
        let mut high = 0;
        for limb in value.0.iter_mut().rev() {
            let low = *limb << (64 - shift);
            *limb = (*limb >> shift) | high;
            high = low;
        }
    }
    reduce_once(value, curve.order.modulus)
}

/// FIPS 186-5 6.4.1, with nonces supplied by the hedged RFC 6979 generator.
pub(crate) fn sign_digest<const N: usize>(
    curve: &Curve<N>,
    private: &Secret<N>,
    digest: &[u8],
    mut next_nonce: impl FnMut() -> Secret<N>,
) -> Result<(Uint<N>, Uint<N>), Error> {
    let order = &curve.order;
    let e = Secret(order.to_mont(digest_scalar(curve, digest)));
    let d = Secret(order.to_mont(private.0));
    loop {
        let nonce = next_nonce();
        let mut point = curve.generator().mul(nonce.0, curve);
        let affine = point.to_affine(curve);
        point.zeroize();
        let (x, _) = affine.ok_or_else(Error::new)?;
        let r = reduce_once(x, order.modulus);
        let inverse = Secret(order.invert(order.to_mont(nonce.0)));
        let product = Secret(order.mul(order.to_mont(r), d.0));
        let sum = Secret(order.add(e.0, product.0));
        let s = order.from_mont(order.mul(inverse.0, sum.0));
        if bool::from(!r.ct_eq(&Uint::ZERO) & !s.ct_eq(&Uint::ZERO)) {
            return Ok((r, s));
        }
    }
}

/// FIPS 186-5 6.4.2; all inputs in this routine are public.
pub(crate) fn verify_digest<const N: usize>(
    curve: &Curve<N>,
    point: &Point<N>,
    digest: &[u8],
    r: Uint<N>,
    s: Uint<N>,
) -> bool {
    let order = &curve.order;
    let inverse = order.invert(order.to_mont(s));
    let e = order.to_mont(digest_scalar(curve, digest));
    let u = order.from_mont(order.mul(e, inverse));
    let v = order.from_mont(order.mul(order.to_mont(r), inverse));
    curve
        .generator()
        .mul_add_public(u, point, v, curve)
        .has_signature_x(r, curve)
}

fn sqrt_exponent<const N: usize>(modulus: Uint<N>) -> Uint<N> {
    // Both field primes are 3 mod 4 and p + 1 fits in the limb width.
    let mut result = modulus;
    let mut carry = true;
    for limb in &mut result.0 {
        let (sum, next) = limb.overflowing_add(u64::from(carry));
        *limb = sum;
        carry = next;
    }
    let mut high = 0;
    for limb in result.0.iter_mut().rev() {
        let next = *limb << 62;
        *limb = (*limb >> 2) | high;
        high = next;
    }
    result
}

/// Accept only canonical SEC1 compressed or uncompressed finite points.
pub(crate) fn decode_point<const N: usize>(
    curve: &Curve<N>,
    encoded: &[u8],
) -> Option<(Point<N>, Uint<N>, Uint<N>)> {
    let (x, y) = match encoded.first().copied()? {
        4 if encoded.len() == 1 + 2 * curve.bytes => (
            Uint::from_be_bytes(&encoded[1..1 + curve.bytes]),
            Uint::from_be_bytes(&encoded[1 + curve.bytes..]),
        ),
        prefix @ (2 | 3) if encoded.len() == 1 + curve.bytes => {
            let x = Uint::from_be_bytes(&encoded[1..]);
            let field = &curve.field;
            if !bool::from(x.ct_lt(&field.modulus)) {
                return None;
            }
            let xm = field.to_mont(x);
            let x3 = field.mul(field.square(xm), xm);
            let rhs = field.add(
                field.sub(x3, field.add(field.add(xm, xm), xm)),
                field.to_mont(curve.b),
            );
            let ym = field.pow_public(rhs, sqrt_exponent(field.modulus));
            if !bool::from(field.square(ym).ct_eq(&rhs)) {
                return None;
            }
            let negative = field.sub(Uint::ZERO, ym);
            let y = field.from_mont(ym);
            let flip = subtle::Choice::from(((y.0[0] as u8) ^ prefix) & 1);
            let selected = field.from_mont(Uint::conditional_select(&ym, &negative, flip));
            if (selected.0[0] as u8 & 1) != (prefix & 1) {
                return None;
            }
            (x, selected)
        }
        _ => return None,
    };
    let point = curve.point_from_affine(x, y)?;
    Some((point, x, y))
}

macro_rules! curve_api {
    ($limbs:literal, $hash:ty, $nonce_uint:ty, $nonce_bytes:literal) => {
        use crate::api::{self, Secret};
        use crate::arithmetic::Uint;
        use der::{Reader, SliceReader, asn1::UintRef};
        use sha2::Digest;
        use signature::{
            Error, RandomizedSigner,
            hazmat::RandomizedPrehashSigner,
            rand_core::{CryptoRng, TryCryptoRng},
        };
        use zeroize::{Zeroize, Zeroizing};

        /// An owned compressed or uncompressed SEC1 public-key encoding.
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct EncodedPoint {
            bytes: [u8; PUBLIC_KEY_BYTES],
            len: usize,
        }
        impl EncodedPoint {
            /// Returns the encoded point including its SEC1 prefix.
            pub fn as_bytes(&self) -> &[u8] {
                &self.bytes[..self.len]
            }
        }
        impl AsRef<[u8]> for EncodedPoint {
            fn as_ref(&self) -> &[u8] {
                self.as_bytes()
            }
        }

        /// A validated fixed-width, big-endian `r || s` signature.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub struct Signature([u8; SIGNATURE_BYTES]);
        impl Signature {
            /// Parses two nonzero scalars smaller than the curve order.
            ///
            /// # Errors
            /// Returns an error for a wrong length or an out-of-range component.
            pub fn from_slice(bytes: &[u8]) -> Result<Self, Error> {
                let bytes: [u8; SIGNATURE_BYTES] = bytes.try_into().map_err(|_| Error::new())?;
                let r = Uint::from_be_bytes(&bytes[..SECRET_KEY_BYTES]);
                let s = Uint::from_be_bytes(&bytes[SECRET_KEY_BYTES..]);
                if !api::valid_scalar(&r, &CURVE) || !api::valid_scalar(&s, &CURVE) {
                    return Err(Error::new());
                }
                Ok(Self(bytes))
            }
            /// Parses an ASN.1 DER signature, enforcing canonical integers and scalar bounds.
            ///
            /// # Errors
            /// Returns an error for a malformed encoding or an out-of-range component.
            pub fn from_der(bytes: &[u8]) -> Result<Self, Error> {
                let decode = || -> Result<_, der::Error> {
                    let mut reader = SliceReader::new(bytes)?;
                    let (r, s) = reader.sequence(|reader| {
                        Ok::<_, der::Error>((
                            reader.decode::<UintRef<'_>>()?,
                            reader.decode::<UintRef<'_>>()?,
                        ))
                    })?;
                    reader.finish()?;
                    Ok((r.as_bytes(), s.as_bytes()))
                };
                let (r, s) = decode().map_err(|_| Error::new())?;
                if r.len() > SECRET_KEY_BYTES || s.len() > SECRET_KEY_BYTES {
                    return Err(Error::new());
                }
                let mut raw = [0; SIGNATURE_BYTES];
                raw[SECRET_KEY_BYTES - r.len()..SECRET_KEY_BYTES].copy_from_slice(r);
                raw[SIGNATURE_BYTES - s.len()..].copy_from_slice(s);
                Self::from_slice(&raw)
            }
            /// Encodes this signature as an ASN.1 DER sequence of integers.
            pub fn to_der(&self) -> api::DerSignature {
                api::DerSignature::new(&self.0[..SECRET_KEY_BYTES], &self.0[SECRET_KEY_BYTES..])
            }
            /// Returns the fixed-width raw signature, preserving leading zeroes.
            pub const fn to_bytes(&self) -> [u8; SIGNATURE_BYTES] {
                self.0
            }
        }
        impl AsRef<[u8]> for Signature {
            fn as_ref(&self) -> &[u8] {
                &self.0
            }
        }

        /// A validated finite public key with prepared projective coordinates.
        #[derive(Clone, Copy, Debug)]
        pub struct VerifyingKey {
            point: crate::point::Point<$limbs>,
            x: Uint<$limbs>,
            y: Uint<$limbs>,
        }
        impl PartialEq for VerifyingKey {
            fn eq(&self, other: &Self) -> bool {
                self.x == other.x && self.y == other.y
            }
        }
        impl Eq for VerifyingKey {}
        impl VerifyingKey {
            /// Validates a compressed or uncompressed SEC1 public key.
            ///
            /// # Errors
            /// Rejects infinity, noncanonical coordinates and off-curve points.
            pub fn from_sec1_bytes(bytes: &[u8]) -> Result<Self, Error> {
                let (point, x, y) = api::decode_point(&CURVE, bytes).ok_or_else(Error::new)?;
                Ok(Self { point, x, y })
            }
            /// Encodes this key in compressed or uncompressed SEC1 format.
            pub fn to_sec1_point(&self, compressed: bool) -> EncodedPoint {
                let mut result = EncodedPoint {
                    bytes: [0; PUBLIC_KEY_BYTES],
                    len: PUBLIC_KEY_BYTES,
                };
                self.x
                    .write_be_bytes(&mut result.bytes[1..1 + SECRET_KEY_BYTES]);
                if compressed {
                    result.bytes[0] = 2 | (self.y.0[0] as u8 & 1);
                    result.len = 1 + SECRET_KEY_BYTES;
                } else {
                    result.bytes[0] = 4;
                    self.y
                        .write_be_bytes(&mut result.bytes[1 + SECRET_KEY_BYTES..]);
                }
                result
            }
        }

        /// A nonzero private scalar and its prepared public key.
        /// Owned scalar storage is zeroized on drop; Debug redacts the scalar.
        pub struct SigningKey {
            scalar: Secret<$limbs>,
            public: VerifyingKey,
        }
        impl core::fmt::Debug for SigningKey {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_struct("SigningKey")
                    .field("scalar", &"[REDACTED]")
                    .field("public", &self.public)
                    .finish()
            }
        }
        impl SigningKey {
            fn from_scalar(scalar: Secret<$limbs>) -> Result<Self, Error> {
                let mut point = CURVE.generator().mul(scalar.0, &CURVE);
                let affine = point.to_affine(&CURVE);
                point.zeroize();
                let (x, y) = affine.ok_or_else(Error::new)?;
                let point = CURVE.point_from_affine(x, y).ok_or_else(Error::new)?;
                Ok(Self {
                    scalar,
                    public: VerifyingKey { point, x, y },
                })
            }
            /// Imports an exact-width private scalar in `[1, n-1]`.
            ///
            /// # Errors
            /// Rejects an incorrect width, zero or a scalar at least the order.
            pub fn from_slice(bytes: &[u8]) -> Result<Self, Error> {
                if bytes.len() != SECRET_KEY_BYTES {
                    return Err(Error::new());
                }
                let scalar = Secret(Uint::from_be_bytes(bytes));
                if !api::valid_scalar(&scalar.0, &CURVE) {
                    return Err(Error::new());
                }
                Self::from_scalar(scalar)
            }
            /// Exports the private scalar. The caller must protect this copy.
            pub fn to_bytes(&self) -> [u8; SECRET_KEY_BYTES] {
                let mut bytes = [0; SECRET_KEY_BYTES];
                self.scalar.0.write_be_bytes(&mut bytes);
                bytes
            }
            /// Borrows the corresponding prepared public key.
            pub const fn verifying_key(&self) -> &VerifyingKey {
                &self.public
            }
        }
        impl From<&SigningKey> for VerifyingKey {
            fn from(key: &SigningKey) -> Self {
                key.public
            }
        }

        impl RandomizedSigner<Signature> for SigningKey {
            fn try_sign_with_rng<R: TryCryptoRng + ?Sized>(
                &self,
                rng: &mut R,
                message: &[u8],
            ) -> Result<Signature, Error> {
                self.sign_prehash_with_rng(rng, &<$hash>::digest(message))
            }
        }

        impl RandomizedPrehashSigner<Signature> for SigningKey {
            fn sign_prehash_with_rng<R: TryCryptoRng + ?Sized>(
                &self,
                rng: &mut R,
                digest: &[u8],
            ) -> Result<Signature, Error> {
                if digest.is_empty() {
                    return Err(Error::new());
                }

                let mut entropy = Zeroizing::new([0; SECRET_KEY_BYTES]);
                rng.try_fill_bytes(entropy.as_mut())
                    .map_err(|_| Error::new())?;
                let private = Zeroizing::new(self.to_bytes());
                let mut order_bytes = [0; $nonce_bytes];
                CURVE.order.modulus.write_be_bytes(&mut order_bytes);
                let order = <$nonce_uint>::from_be_slice(&order_bytes);
                let mut nonces = rfc6979::KGenerator::<$hash, _>::new(
                    private.as_ref(),
                    digest,
                    entropy.as_ref(),
                    &order,
                );
                let mut nonce_bytes = Zeroizing::new([0; SECRET_KEY_BYTES]);
                let (r, s) = api::sign_digest(&CURVE, &self.scalar, digest, || {
                    nonces.fill_next_k(nonce_bytes.as_mut());
                    Secret(Uint::from_be_bytes(nonce_bytes.as_ref()))
                })?;

                let mut raw = [0; SIGNATURE_BYTES];
                r.write_be_bytes(&mut raw[..SECRET_KEY_BYTES]);
                s.write_be_bytes(&mut raw[SECRET_KEY_BYTES..]);
                Ok(Signature(raw))
            }
        }

        /// Generates a private key from caller-supplied cryptographic randomness.
        pub fn key_gen(rng: &mut impl CryptoRng) -> SigningKey {
            SigningKey::from_scalar(api::random_scalar(&CURVE, rng))
                .expect("nonzero scalar on a prime-order curve")
        }
        /// Hashes a message once and signs it with RFC 6979 and caller-supplied entropy.
        ///
        /// # Errors
        /// Returns an error if the internal point computation fails.
        pub fn sign(
            key: &SigningKey,
            message: &[u8],
            rng: &mut impl CryptoRng,
        ) -> Result<Signature, Error> {
            key.try_sign_with_rng(rng, message)
        }
        /// Signs an exact-width digest without hashing it again.
        ///
        /// # Errors
        /// Returns an error if the internal point computation fails.
        pub fn sign_prehash(
            key: &SigningKey,
            digest: &[u8; DIGEST_BYTES],
            rng: &mut impl CryptoRng,
        ) -> Result<Signature, Error> {
            key.sign_prehash_with_rng(rng, digest)
        }
        /// Hashes the message once and verifies a raw fixed-width signature.
        /// Malformed keys or signatures return false.
        pub fn verify(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
            let Ok(signature) = Signature::from_slice(signature) else {
                return false;
            };
            let Ok(key) = VerifyingKey::from_sec1_bytes(public_key) else {
                return false;
            };
            signature::Verifier::verify(&key, message, &signature).is_ok()
        }
        /// Verifies an exact-width digest without hashing it again.
        /// Malformed keys or signatures return false.
        pub fn verify_prehash(
            public_key: &[u8],
            digest: &[u8; DIGEST_BYTES],
            signature: &[u8],
        ) -> bool {
            let Ok(signature) = Signature::from_slice(signature) else {
                return false;
            };
            let Ok(key) = VerifyingKey::from_sec1_bytes(public_key) else {
                return false;
            };
            signature::hazmat::PrehashVerifier::verify_prehash(&key, digest, &signature).is_ok()
        }
        impl signature::Verifier<Signature> for VerifyingKey {
            fn verify(&self, message: &[u8], signature: &Signature) -> Result<(), Error> {
                signature::hazmat::PrehashVerifier::verify_prehash(
                    self,
                    &<$hash>::digest(message),
                    signature,
                )
            }
        }
        impl signature::hazmat::PrehashVerifier<Signature> for VerifyingKey {
            fn verify_prehash(&self, digest: &[u8], signature: &Signature) -> Result<(), Error> {
                if digest.is_empty() {
                    return Err(Error::new());
                }
                let r = Uint::from_be_bytes(&signature.0[..SECRET_KEY_BYTES]);
                let s = Uint::from_be_bytes(&signature.0[SECRET_KEY_BYTES..]);
                if api::verify_digest(&CURVE, &self.point, digest, r, s) {
                    Ok(())
                } else {
                    Err(Error::new())
                }
            }
        }
    };
}

pub(crate) use curve_api;
