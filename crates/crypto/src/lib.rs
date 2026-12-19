#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(feature = "sphincs", doc = include_str!("../README.md"))]
#![cfg_attr(
    not(feature = "sphincs"),
    doc = "Signing traits and scheme identifiers."
)]

#[cfg(feature = "ml-dsa")]
pub mod ml_dsa;
#[cfg(feature = "sphincs")]
pub mod sphincs;
mod traits;

pub use traits::{Signer, Verifier};

/// Identifies a signature scheme independently of the enabled backends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Scheme {
    /// leanSPHINCS.
    LeanSphincs,
    /// ML-DSA-44 (FIPS 204).
    MlDsa44,
    /// ML-DSA-65 (FIPS 204).
    MlDsa65,
}

#[cfg(feature = "ml-dsa")]
trait ParameterSet {
    const SCHEME: Scheme;
}
