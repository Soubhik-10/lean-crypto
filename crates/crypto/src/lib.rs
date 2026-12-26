#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(feature = "sphincs", doc = include_str!("../README.md"))]
#![cfg_attr(
    not(feature = "sphincs"),
    doc = "Signing traits and scheme identifiers."
)]

#[cfg(any(feature = "ml-dsa", feature = "slh-dsa"))]
mod dsa;
#[cfg(any(feature = "p384", feature = "p521"))]
pub mod ecdsa;
#[cfg(feature = "ml-dsa")]
pub use lean_ml_dsa as ml_dsa;
#[cfg(feature = "slh-dsa")]
pub use lean_slh_dsa as slh_dsa;
#[cfg(feature = "sphincs")]
pub mod sphincs;
mod traits;

pub use traits::{Signer, Verifier};

/// Identifies a signature scheme independently of the enabled backends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Scheme {
    /// Historical leanSPHINCS beta.3 identifier, reserved for existing records.
    LeanSphincs,
    /// ML-DSA-44 (FIPS 204).
    MlDsa44,
    /// ML-DSA-65 (FIPS 204).
    MlDsa65,
    /// SLH-DSA-SHAKE-256s (FIPS 205).
    SlhDsaShake256s,
    /// SLH-DSA-SHAKE-256f (FIPS 205).
    SlhDsaShake256f,
    /// SLH-DSA-SHAKE-128s (FIPS 205).
    SlhDsaShake128s,
    /// ECDSA over P-384 with SHA-384.
    EcdsaP384,
    /// ECDSA over P-521 with SHA-512.
    EcdsaP521,
    /// Standalone leanSPHINCS 160-v1.
    LeanSphincs160,
}
