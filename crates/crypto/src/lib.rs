#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(feature = "sphincs", doc = include_str!("../README.md"))]
#![cfg_attr(
    not(feature = "sphincs"),
    doc = "Signing traits and scheme identifiers."
)]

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
}
