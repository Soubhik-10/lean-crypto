//! Merkle hashing.

use super::field::K;
use super::hash::{Digest, keccak_hash};

pub fn hash_pair(left: &[u8], right: &[u8]) -> Digest {
    let mut pair = [0u8; 64];
    pair[..32].copy_from_slice(left);
    pair[32..].copy_from_slice(right);
    keccak_hash(&pair)
}

pub(crate) fn hash_leaf(image: &[K]) -> Digest {
    let mut hash = alloy_primitives::Keccak256::new();
    for word in image {
        hash.update(word.to_bytes());
    }
    Digest(hash.finalize().0)
}
