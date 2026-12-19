#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

#[cfg(feature = "p384")]
pub mod p384;
#[cfg(feature = "p521")]
pub mod p521;

#[cfg(any(feature = "p384", feature = "p521"))]
pub use signature::{Error, rand_core};
