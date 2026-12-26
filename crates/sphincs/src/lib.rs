//! Allocation-free key generation, deterministic signing and verification for
//! leanSPHINCS 160-v1 from leanVM bindings v0.26.0.
//!
//! Keys and messages are exactly 40 bytes. Signatures are 6,772 bytes. The
//! caller supplies a uniformly random secret 32-byte seed and counts all
//! signing requests across devices, including repeats and failures, against
//! the limit of 130,687 requests per seed. This crate does not count requests.
//!
//! A cached signer retains about 40 KiB inline and needs additional stack
//! space during construction and signing. The protocol is experimental.
//!
//! The crate root and [`v160`] expose the same types and functions. The
//! original `v160` feature is accepted for compatibility with existing callers.

#![no_std]
#![cfg_attr(not(feature = "fast-keccak"), forbid(unsafe_code))]
#![deny(unsafe_code)]

mod params;
pub mod v160;

#[doc(inline)]
pub use v160::*;
