//! Independent, reference-derived aggregate-proof verification for leanVM.
//!
//! The verifier uses `no_std` and `alloc`; its only runtime dependency is the
//! workspace's Alloy primitives. The pinned reference is used only in tests.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

// Keep the reference's numeric indexing and protocol argument lists for review.
#[allow(
    unreachable_pub,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]
mod vm;

mod claims;
mod error;
mod profile;
mod proof;
mod verifier;

pub use alloy_primitives::B256;
/// Size of a public key in either signature scheme.
pub const PUBLIC_KEY_BYTES: usize = 40;
/// Size of a message in either signature scheme.
pub const MESSAGE_BYTES: usize = 40;
/// A leanSPHINCS public key, encoded as the public parameter followed by the root.
pub type PublicKey = alloy_primitives::FixedBytes<PUBLIC_KEY_BYTES>;
/// An exact leanSPHINCS message.
pub type Message = alloy_primitives::FixedBytes<MESSAGE_BYTES>;
pub use claims::AggregateClaims;
pub use error::VerifyError;
pub use profile::{
    BYTECODE_VARIABLES, DEFERRED_BYTES, FIELD_BYTES, PROGRAM_IV, PROGRAM_WORDS, REFERENCE_REVISION,
};
pub use proof::AggregateProof;
pub use verifier::Verifier;
