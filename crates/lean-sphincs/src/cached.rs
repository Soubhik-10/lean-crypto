//! Reusable public top-tree state for deterministic signing.

use crate::{
    SignError, Signature,
    hash::HashContext,
    params::NODE_BYTES,
    signing::{COUNTER_LIMIT, expand_key, sign_prepared},
    tree::TopTree,
};
use alloy_primitives::B256;

/// A signing seed borrowed with its prepared public key and top tree.
///
/// Preparation builds approximately 32 KiB of public tree nodes once. Reusing
/// this value avoids rebuilding them for each message and requires no allocator.
/// The seed stays borrowed for the lifetime of the key; no additional owned
/// secret seed or derived secret is retained in the cache.
pub struct SigningKey<'a> {
    pub(crate) seed: &'a B256,
    pub(crate) public_key: B256,
    pub(crate) top: TopTree,
}

impl<'a> SigningKey<'a> {
    /// Prepares the public key and reusable top tree for `secret_seed`.
    pub fn new(secret_seed: &'a B256) -> Self {
        let (pk_seed, _) = expand_key(secret_seed);
        let mut public_key = B256::ZERO;
        public_key[..NODE_BYTES].copy_from_slice(pk_seed.as_slice());
        let mut address = HashContext::new(&public_key);
        let top = TopTree::new(&mut address, secret_seed);
        public_key[NODE_BYTES..].copy_from_slice(top.root().as_slice());
        Self {
            seed: secret_seed,
            public_key,
            top,
        }
    }

    /// Returns the public key corresponding to the borrowed signing seed.
    pub fn public_key(&self) -> B256 {
        self.public_key
    }

    /// Signs a message digest while reusing the prepared public tree.
    ///
    /// The output and errors are identical to [`crate::sign`]. The same signing
    /// domain and per-seed message budget apply across every use of the seed.
    ///
    /// # Errors
    ///
    /// Returns [`SignError::CounterExhausted`] if a layer exhausts its encoding
    /// counters. No partial signature is returned.
    pub fn sign(&self, message: &B256) -> Result<Signature, SignError> {
        self.sign_with_limit(message, COUNTER_LIMIT)
    }

    pub(crate) fn sign_with_limit(
        &self,
        message: &B256,
        counter_limit: u64,
    ) -> Result<Signature, SignError> {
        let (pk_seed, sk_prf) = expand_key(self.seed);
        sign_prepared(
            self.seed,
            message,
            &pk_seed,
            &sk_prf,
            &self.public_key,
            &self.top,
            counter_limit,
        )
    }

    #[cfg_attr(not(feature = "parallel"), allow(dead_code))]
    pub(crate) fn from_top(secret_seed: &'a B256, top: TopTree) -> Self {
        let (pk_seed, _) = expand_key(secret_seed);
        let mut public_key = B256::ZERO;
        public_key[..NODE_BYTES].copy_from_slice(pk_seed.as_slice());
        public_key[NODE_BYTES..].copy_from_slice(top.root().as_slice());
        Self {
            seed: secret_seed,
            public_key,
            top,
        }
    }
}
