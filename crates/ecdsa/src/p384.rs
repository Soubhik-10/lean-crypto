//! ECDSA over P-384 with SHA-384.
//!
//! Message signing hashes the message once with SHA-384. The prehash functions
//! accept an existing 48-byte SHA-384 digest. Public keys use compressed or
//! uncompressed SEC1 encodings. Signatures use 96-byte, big-endian `r || s`.
//! Both high and low `s` values are accepted. Protocol framing and DER encoding
//! are outside these functions.

pub use p384_backend::ecdsa::{Signature, SigningKey, VerifyingKey};
use p384_backend::elliptic_curve::Generate;
use signature::{
    Error, RandomizedSigner, Verifier,
    hazmat::{PrehashVerifier, RandomizedPrehashSigner},
    rand_core::CryptoRng,
};

/// Size of a SHA-384 digest.
pub const DIGEST_BYTES: usize = 48;
/// Size of a big-endian private scalar.
pub const SECRET_KEY_BYTES: usize = 48;
/// Size of an uncompressed SEC1 public key, including its prefix byte.
pub const PUBLIC_KEY_BYTES: usize = 97;
/// Size of a fixed-width signature, `r || s`.
pub const SIGNATURE_BYTES: usize = 96;

/// Generates a private key using caller-supplied cryptographic randomness.
pub fn key_gen(rng: &mut impl CryptoRng) -> SigningKey {
    SigningKey::generate_from_rng(rng)
}

/// Signs a message with SHA-384 and caller-supplied nonce randomness.
///
/// # Errors
///
/// Returns an error if the backend cannot produce a signature.
pub fn sign(
    key: &SigningKey,
    message: &[u8],
    rng: &mut impl CryptoRng,
) -> Result<Signature, Error> {
    key.try_sign_with_rng(rng, message)
}

/// Signs a SHA-384 digest without hashing it again.
///
/// # Errors
///
/// Returns an error if the backend cannot produce a signature.
pub fn sign_prehash(
    key: &SigningKey,
    digest: &[u8; DIGEST_BYTES],
    rng: &mut impl CryptoRng,
) -> Result<Signature, Error> {
    key.sign_prehash_with_rng(rng, digest)
}

/// Verifies a raw signature after hashing `message` once with SHA-384.
///
/// Returns false for invalid SEC1 public keys, incorrect signature lengths,
/// out-of-range components or a signature that does not verify.
pub fn verify(public_key: &[u8], message: &[u8], signature: &[u8]) -> bool {
    let (Ok(key), Ok(signature)) = (
        VerifyingKey::from_sec1_bytes(public_key),
        Signature::from_slice(signature),
    ) else {
        return false;
    };
    key.verify(message, &signature).is_ok()
}

/// Verifies a raw signature over an existing SHA-384 digest without rehashing.
///
/// Rejects malformed keys, malformed signatures and signatures that do not verify.
pub fn verify_prehash(public_key: &[u8], digest: &[u8; DIGEST_BYTES], signature: &[u8]) -> bool {
    let (Ok(key), Ok(signature)) = (
        VerifyingKey::from_sec1_bytes(public_key),
        Signature::from_slice(signature),
    ) else {
        return false;
    };
    key.verify_prehash(digest, &signature).is_ok()
}
