//! leanSPHINCS 160-v1 from leanVM bindings v0.25.0 at
//! `9e2be15fa108cebd2b374f20e7e5955af6cacdbf`.
//!
//! The caller supplies the exact 40-byte message. The standard profile permits
//! at most 130,687 signing requests per seed across all devices, including
//! repeated messages and requests that fail. This module does not count requests.
//!
//! A cached signer retains about 40 KiB of public tree nodes inline. Allow
//! additional stack space for key construction and signing on embedded targets.
//! The 144-bit source certificate does not cover this parameter set.

#[path = "../fors.rs"]
mod fors;
#[path = "../hash.rs"]
mod hash;
mod params;
#[path = "../signature.rs"]
mod signature;
#[path = "../signing.rs"]
mod signing;
#[path = "../tree.rs"]
mod tree;
#[path = "../verifier.rs"]
mod verifier;
#[path = "../wots/core.rs"]
mod wots;

pub use alloy_primitives::B256;
#[cfg(feature = "v160-parallel")]
pub use rayon_core::{ThreadPool, ThreadPoolBuilder};
pub use signing::{SignError, SigningKey, key_gen, sign};

#[cfg(feature = "v160-parallel")]
impl SigningKey<'_> {
    /// Signs using a caller-supplied pool for the two lower XMSS trees.
    ///
    /// Construct the pool once outside signing. Count each request, including
    /// repeats and failures, toward the same per-seed [`SIGNATURE_LIMIT`].
    ///
    /// # Errors
    ///
    /// Returns the same search exhaustion errors as [`Self::sign`].
    pub fn sign_parallel(
        &self,
        message: &Message,
        pool: &ThreadPool,
    ) -> Result<Signature, SignError> {
        let (pk_seed, sk_prf) = signing::expand_key(self.seed);
        signing::sign_prepared(
            self.seed,
            message,
            signing::COUNTER_LIMIT,
            &self.public_key,
            &self.top,
            signing::randomizer(&sk_prf, &pk_seed, message),
            Some(pool),
        )
    }
}

/// Encoded public key size, `PK.seed || PK.root`.
pub const PUBLIC_KEY_BYTES: usize = 40;
/// Exact message size.
pub const MESSAGE_BYTES: usize = 40;
/// Complete serialized signature size.
pub const SIGNATURE_BYTES: usize = 6772;
/// Maximum signing requests per standard key, including repeats and failures.
pub const SIGNATURE_LIMIT: u64 = 130_687;

/// A public key with 20-byte seed and root fields.
pub type PublicKey = alloy_primitives::FixedBytes<PUBLIC_KEY_BYTES>;
/// The exact message to sign, without padding or transaction hashing.
pub type Message = alloy_primitives::FixedBytes<MESSAGE_BYTES>;
/// A complete encoded 160-v1 signature.
pub type Signature = alloy_primitives::FixedBytes<SIGNATURE_BYTES>;
pub(crate) type Node = alloy_primitives::FixedBytes<{ params::NODE_BYTES }>;

/// Verifies a 160-v1 signature over all 40 bytes of `message`.
///
/// Rejects malformed signatures and any length other than [`SIGNATURE_BYTES`].
/// Reads the signature in place without heap allocation.
pub fn verify(public_key: &PublicKey, message: &Message, signature: &[u8]) -> bool {
    signature.len() == SIGNATURE_BYTES
        && verifier::recover_root(public_key, message, signature)
            .is_some_and(|root| root.as_slice() == &public_key[params::NODE_BYTES..])
}

const _: () = assert!(
    SIGNATURE_BYTES
        == params::NODE_BYTES
            + params::FORS_BYTES
            + 3 * params::WOTS_BYTES
            + (5 + 5 + 20) * params::NODE_BYTES
);
