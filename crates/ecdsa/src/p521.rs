//! ECDSA over P-521 with SHA-512.
//!
//! Public keys use compressed or uncompressed SEC1 encoding. Signatures use
//! fixed-width, big-endian `r || s`, with 66 bytes per scalar. Keep leading zero
//! bytes in both scalars and public-key coordinates. Signing obtains its nonce
//! from the caller's cryptographic random-number generator.

use signature::{
    RandomizedSigner, Verifier,
    hazmat::{PrehashVerifier, RandomizedPrehashSigner},
    rand_core::CryptoRng,
};

pub use p521_backend::ecdsa::{Signature, SigningKey, VerifyingKey};
use p521_backend::elliptic_curve::Generate;

/// Size of a SHA-512 digest.
pub const DIGEST_BYTES: usize = 64;
/// Size of a big-endian private scalar.
pub const SECRET_KEY_BYTES: usize = 66;
/// Size of an uncompressed SEC1 public key, including its prefix.
pub const PUBLIC_KEY_BYTES: usize = 133;
/// Size of the raw `r || s` signature.
pub const SIGNATURE_BYTES: usize = 132;

/// Generates a private key using the caller's cryptographic RNG.
pub fn key_gen(rng: &mut impl CryptoRng) -> SigningKey {
    SigningKey::generate_from_rng(rng)
}

/// Hashes `message` once with SHA-512 and signs it using the caller's RNG.
///
/// # Errors
///
/// Returns an error if the backend cannot produce a signature.
pub fn sign(
    key: &SigningKey,
    message: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<Signature, signature::Error> {
    key.try_sign_with_rng(rng, message)
}

/// Signs a SHA-512 digest directly, without hashing it again.
///
/// # Errors
///
/// Returns an error if the backend cannot produce a signature.
pub fn sign_prehash(
    key: &SigningKey,
    digest: &[u8; DIGEST_BYTES],
    rng: &mut impl CryptoRng,
) -> Result<Signature, signature::Error> {
    key.sign_prehash_with_rng(rng, digest)
}

/// Hashes `message` once with SHA-512 and verifies a raw signature.
///
/// Returns false for an invalid SEC1 key, malformed or out-of-range signature,
/// or failed verification. DER signatures are not accepted.
pub fn verify(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (Ok(key), Ok(signature)) = (
        VerifyingKey::from_sec1_bytes(public_key),
        Signature::from_slice(signature),
    ) else {
        return false;
    };
    key.verify(message, &signature).is_ok()
}

/// Verifies a raw signature over a SHA-512 digest without hashing it again.
///
/// Returns false for malformed keys or signatures and failed verification.
pub fn verify_prehash(public_key: &[u8], digest: &[u8; DIGEST_BYTES], signature: &[u8]) -> bool {
    let (Ok(key), Ok(signature)) = (
        VerifyingKey::from_sec1_bytes(public_key),
        Signature::from_slice(signature),
    ) else {
        return false;
    };
    key.verify_prehash(digest, &signature).is_ok()
}
