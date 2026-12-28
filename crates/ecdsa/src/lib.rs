#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

#[cfg(any(feature = "p384", feature = "p521"))]
mod api;
#[cfg(any(feature = "p384", feature = "p521"))]
mod arithmetic;
#[cfg(any(feature = "p384", feature = "p521"))]
mod constants;
#[cfg(any(feature = "p384", feature = "p521"))]
mod point;
#[cfg(all(feature = "native-sha2", any(feature = "p384", feature = "p521")))]
mod sha2;
#[cfg(all(test, feature = "p384", feature = "p521"))]
mod verification_costs;

#[cfg(feature = "p384")]
pub mod p384;
#[cfg(feature = "p521")]
pub mod p521;

#[cfg(any(feature = "p384", feature = "p521"))]
pub use api::DerSignature;
#[cfg(any(feature = "p384", feature = "p521"))]
pub use signature::{Error, rand_core};

mod signing_costs;
