//! Key generation, signing and verification for leanVM's `bindings-v0.23.0-beta.3`
//! leanSPHINCS configuration at `c61a17c4349fc810cb3715cf6d7ae71a871da365`.
//! Enable `v160` for the 40-byte key/message configuration from bindings v0.25.0.
//!
//! This is the Keccak-256 / WOTS+C / FORS configuration with a three-layer
//! hypertree of heights 5, 5 and 18. It is a variant of SLH-DSA, not a verifier
//! for the standardized FIPS 205 parameter sets.
//!
//! Public keys and messages are 36-byte Alloy values. Secret seeds remain [`B256`]. Signatures are
//! borrowed directly from their wire encoding. Verification needs no allocator,
//! signing key, operating system, or VM. Key generation and signing accept a
//! secret seed and also require no allocator. Signing caches approximately 36 KiB
//! of public tree nodes on the stack; verification processes only public values.
//!
//! The protocol and its parameters are still experimental. Passing the reference
//! vectors is not a security audit or a proof of this implementation.

#![no_std]
#![cfg_attr(not(feature = "fast-keccak"), forbid(unsafe_code))]
#![deny(unsafe_code)]
// Both parameter sets compile the same modules with distinct constants and types.
#![allow(clippy::duplicate_mod)]

mod fors;
mod hash;
mod params;
mod signature;
mod signing;
mod tree;
mod verifier;
mod wots;

/// leanSPHINCS 160-v1 from leanVM bindings v0.25.0.
#[cfg(feature = "v160")]
pub mod v160;

pub use alloy_primitives::B256;
pub use signing::{SignError, SigningKey, key_gen, sign};

/// Size of a public key, encoded as `PK.seed || PK.root`.
pub const PUBLIC_KEY_BYTES: usize = 36;

/// Size of the message digest accepted by this configuration.
pub const MESSAGE_BYTES: usize = 36;

/// Size of a complete serialized signature.
pub const SIGNATURE_BYTES: usize = 5646;

/// Maximum distinct messages per standard 144-bit key.
pub const SIGNATURE_LIMIT: u64 = 340_000;

/// A public key, encoded as the 18-byte `PK.seed` followed by the 18-byte `PK.root`.
pub type PublicKey = alloy_primitives::FixedBytes<PUBLIC_KEY_BYTES>;

/// The exact 36-byte message signed by this configuration.
pub type Message = alloy_primitives::FixedBytes<MESSAGE_BYTES>;

pub(crate) type Node = alloy_primitives::FixedBytes<{ params::NODE_BYTES }>;

/// A complete serialized leanSPHINCS signature.
pub type Signature = alloy_primitives::FixedBytes<SIGNATURE_BYTES>;

/// Verifies a signature over an exact 36-byte message.
///
/// `public_key` is `PK.seed || PK.root`, with 18 bytes per component. `message`
/// is the exact digest being signed; this function performs no transaction
/// hashing or domain separation on the caller's behalf.
///
/// Returns `false` for an incorrect signature or any signature length other than
/// [`SIGNATURE_BYTES`]. Public-key and message lengths are enforced by their types.
/// The signature is read in place, and no heap allocation is performed.
pub fn verify(public_key: &PublicKey, message: &Message, signature: &[u8]) -> bool {
    signature.len() == SIGNATURE_BYTES
        && verifier::recover_root(public_key, message, signature)
            .is_some_and(|root| root.as_slice() == &public_key[params::NODE_BYTES..])
}
