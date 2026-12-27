//! Deterministic signing and public-key derivation from a 32-byte secret seed.

use super::{
    Message, Node, PublicKey, Signature, fors,
    hash::{HashContext, message_digest, truncate},
    params::{
        CONTEXT, FORS_BYTES, KEPT_HEIGHT, LAYER_HEIGHTS, MAX_TREE_HEIGHT, NODE_BYTES, SEED_TAG,
        WOTS_BYTES, digest_index,
    },
    tree::{TopTree, build_xmss, top_root},
    wots,
};
use alloy_primitives::{B256, keccak256_uncached};
use core::fmt;
use zeroize::Zeroize;

pub(super) const COUNTER_LIMIT: u64 = 1 << 32;

/// A signing operation exhausted a bounded search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SignError {
    /// No randomizer selected a kept top-tree leaf within the attempt limit.
    RandomizerExhausted,
    /// All 32-bit counters were exhausted for the given hypertree layer.
    CounterExhausted {
        /// Layer index, counted from the bottom (0, 1 or 2).
        layer: u8,
    },
}

impl fmt::Display for SignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::RandomizerExhausted => f.write_str("no randomizer selects a kept top-tree leaf"),
            Self::CounterExhausted { layer } => {
                write!(f, "no admissible WOTS+C counter for layer {layer}")
            }
        }
    }
}

impl core::error::Error for SignError {}

/// A borrowed signing seed with its public key and cached public tree.
///
/// Reuse the key across messages to avoid rebuilding the top tree. The caller
/// must track this parameter set's [`super::SIGNATURE_LIMIT`] across all uses of
/// the seed, following the accounting described by that constant.
///
/// The public tree is stored inline. A stack-allocated key needs additional
/// space for construction and signing. Check peak stack usage on the target
/// before signing on a small stack.
pub struct SigningKey<'a> {
    pub(super) seed: &'a B256,
    pub(super) public_key: PublicKey,
    pub(super) top: TopTree,
}

impl fmt::Debug for SigningKey<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SigningKey { .. }")
    }
}

impl<'a> SigningKey<'a> {
    /// Borrows a uniformly random secret seed and builds the public tree once.
    pub fn from_seed(seed: &'a B256) -> Self {
        let (pk_seed, mut sk_prf) = expand_key(seed);
        sk_prf.0.zeroize();
        let mut public_key = PublicKey::ZERO;
        let top = build_top(seed, &pk_seed, &mut public_key);
        Self {
            seed,
            public_key,
            top,
        }
    }

    /// Returns the cached public key.
    pub const fn public_key(&self) -> PublicKey {
        self.public_key
    }

    /// Signs a domain-separated message using the prepared tree.
    ///
    /// # Errors
    ///
    /// Returns the same search exhaustion errors as [`sign`].
    pub fn sign(&self, message: &Message) -> Result<Signature, SignError> {
        // Derive the PRF key on demand so the cache contains only public data.
        let (pk_seed, mut sk_prf) = expand_key(self.seed);
        let initial = randomizer(&sk_prf, &pk_seed, message);
        sk_prf.0.zeroize();
        sign_prepared(
            self.seed,
            message,
            COUNTER_LIMIT,
            &self.public_key,
            &self.top,
            initial,
            #[cfg(feature = "v160-parallel")]
            None,
        )
    }
}

/// Derives a public key, encoded as `PK.seed || PK.root`, from a secret seed.
///
/// The caller must generate the seed from 32 uniformly random bytes and keep it
/// secret. This function does not generate randomness or retain the seed.
pub fn key_gen(secret_seed: &B256) -> PublicKey {
    let (pk_seed, mut sk_prf) = expand_key(secret_seed);
    sk_prf.0.zeroize();
    let mut public_key = PublicKey::ZERO;
    public_key[..NODE_BYTES].copy_from_slice(pk_seed.as_slice());
    let mut address = HashContext::new(&public_key);
    address.set_tree(2, 0);
    let mut path = [];
    let root = build_xmss(
        &mut address,
        secret_seed,
        KEPT_HEIGHT as u32,
        0,
        &mut path,
        #[cfg(feature = "v160-parallel")]
        None,
    );
    let (root, _) = top_root(&mut address, secret_seed, root);
    public_key[NODE_BYTES..].copy_from_slice(root.as_slice());
    public_key
}

/// Signs an exact typed message using a secret seed.
///
/// Signing is deterministic. The caller supplies the signing domain and tracks
/// this parameter set's [`super::SIGNATURE_LIMIT`] across all uses of the seed.
/// This function does not track that budget or generate randomness. The top tree
/// is built once and reused for its root and authentication path. The cache is
/// stored on the stack, and no heap allocation is needed.
///
/// # Errors
///
/// Returns [`SignError::RandomizerExhausted`] if the randomizer search is exhausted,
/// or [`SignError::CounterExhausted`] if all 32-bit encoding counters for a
/// layer are exhausted. No partial signature is returned.
pub fn sign(secret_seed: &B256, message: &Message) -> Result<Signature, SignError> {
    sign_with_limit(secret_seed, message, COUNTER_LIMIT)
}

// Write the public key separately to avoid moving the entire tree through a tuple.
fn build_top(seed: &B256, pk_seed: &Node, public_key: &mut PublicKey) -> TopTree {
    public_key[..NODE_BYTES].copy_from_slice(pk_seed.as_slice());
    let mut address = HashContext::new(public_key);
    let top = TopTree::new(&mut address, seed);
    public_key[NODE_BYTES..].copy_from_slice(top.root().as_slice());
    top
}

pub(super) fn expand_key(seed: &B256) -> (Node, B256) {
    let mut prefix = PublicKey::ZERO;
    prefix[..SEED_TAG.len()].copy_from_slice(SEED_TAG);
    prefix[NODE_BYTES - 1] = KEPT_HEIGHT as u8;
    let mut address = HashContext::new(&prefix);
    address.set_domain(9, 0);
    let mut secrets = address.secrets(seed);
    (Node::new(secrets.take()), B256::new(secrets.take()))
}

pub(super) fn randomizer(sk_prf: &B256, pk_seed: &Node, message: &Message) -> Node {
    let mut input = [0; 32 + NODE_BYTES + 2 + CONTEXT.len() + super::MESSAGE_BYTES];
    input[..32].copy_from_slice(sk_prf.as_slice());
    input[32..32 + NODE_BYTES].copy_from_slice(pk_seed.as_slice());
    let frame_start = 32 + NODE_BYTES;
    input[frame_start + 1] = CONTEXT.len() as u8;
    input[frame_start + 2..frame_start + 2 + CONTEXT.len()].copy_from_slice(CONTEXT);
    input[frame_start + 2 + CONTEXT.len()..].copy_from_slice(message.as_slice());
    let digest = keccak256_uncached(input.as_slice());
    input.zeroize();
    truncate(digest)
}

// Increment the randomizer as a big-endian integer, wrapping at zero.
fn next_randomizer(mut rho: Node) -> Node {
    let mut i = NODE_BYTES;
    while i > 0 {
        i -= 1;
        rho[i] = rho[i].wrapping_add(1);
        if rho[i] != 0 {
            return rho;
        }
    }
    rho
}

fn find_randomizer(
    public_key: &PublicKey,
    message: &Message,
    mut rho: Node,
    limit: u64,
) -> Option<(Node, [u8; super::params::DIGEST_BYTES], u64)> {
    let mut attempt = 0;
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use super::hash::search::{MessageBatch, WIDTH};

        let batch = MessageBatch::new(public_key, message);
        while limit - attempt >= WIDTH as u64 {
            let candidates = core::array::from_fn(|_| {
                let current = rho;
                rho = next_randomizer(rho);
                current
            });
            let digests = batch.digests(candidates);
            for (candidate, digest) in candidates.into_iter().zip(digests) {
                let index = digest_index(&digest);
                if index >> (LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + KEPT_HEIGHT as u32) == 0 {
                    return Some((candidate, digest, index));
                }
            }
            attempt += WIDTH as u64;
        }
    }
    while attempt < limit {
        let digest = message_digest(public_key, message, &rho.0);
        let index = digest_index(&digest);
        if index >> (LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + KEPT_HEIGHT as u32) == 0 {
            return Some((rho, digest, index));
        }
        rho = next_randomizer(rho);
        attempt += 1;
    }
    None
}

fn sign_with_limit(
    seed: &B256,
    message: &Message,
    counter_limit: u64,
) -> Result<Signature, SignError> {
    let (pk_seed, mut sk_prf) = expand_key(seed);
    let mut public_key = PublicKey::ZERO;
    let top = build_top(seed, &pk_seed, &mut public_key);
    let initial = randomizer(&sk_prf, &pk_seed, message);
    sk_prf.0.zeroize();
    sign_prepared(
        seed,
        message,
        counter_limit,
        &public_key,
        &top,
        initial,
        #[cfg(feature = "v160-parallel")]
        None,
    )
}

pub(super) fn sign_prepared(
    seed: &B256,
    message: &Message,
    counter_limit: u64,
    public_key: &PublicKey,
    top: &TopTree,
    initial: Node,
    #[cfg(feature = "v160-parallel")] pool: Option<&rayon_core::ThreadPool>,
) -> Result<Signature, SignError> {
    let mut address = HashContext::new(public_key);
    let (rho, digest, mut index) = find_randomizer(public_key, message, initial, counter_limit)
        .ok_or(SignError::RandomizerExhausted)?;
    let mut tree_index = index;
    let bottom_leaf = super::params::take_layer(&mut tree_index, LAYER_HEIGHTS[0]);
    let mut serialized = Signature::ZERO;
    serialized[..NODE_BYTES].copy_from_slice(rho.as_slice());
    address.set_tree(0, tree_index);
    let mut node = fors::sign(
        &mut address,
        seed,
        &digest,
        bottom_leaf,
        &mut serialized[NODE_BYTES..NODE_BYTES + FORS_BYTES],
    );
    let mut offset = NODE_BYTES + FORS_BYTES;
    let mut layer = 0;
    while layer < LAYER_HEIGHTS.len() {
        let height = LAYER_HEIGHTS[layer];
        let leaf = super::params::take_layer(&mut index, height);
        address.set_tree(layer as u32, index);
        let layer_bytes = WOTS_BYTES + height as usize * NODE_BYTES;
        let output = &mut serialized[offset..offset + layer_bytes];
        if wots::sign(
            &mut address,
            seed,
            leaf,
            &node,
            &mut output[..WOTS_BYTES],
            counter_limit,
        )
        .is_none()
        {
            serialized.0.zeroize();
            return Err(SignError::CounterExhausted { layer: layer as u8 });
        }
        let mut path = [Node::ZERO; MAX_TREE_HEIGHT];
        if layer == LAYER_HEIGHTS.len() - 1 {
            path = top.path(leaf);
        } else {
            node = build_xmss(
                &mut address,
                seed,
                height,
                leaf,
                &mut path[..height as usize],
                #[cfg(feature = "v160-parallel")]
                pool,
            );
        }
        super::signature::write_nodes(&mut output[WOTS_BYTES..], &path);
        offset += layer_bytes;
        layer += 1;
    }
    Ok(serialized)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausted_randomizer_budget_returns_an_error() {
        assert_eq!(
            sign_with_limit(&B256::ZERO, &Message::ZERO, 0),
            Err(SignError::RandomizerExhausted)
        );
    }

    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    #[test]
    fn randomizer_batches_preserve_digest_order_and_budget() {
        use super::super::hash::search::{MessageBatch, WIDTH};

        let key = PublicKey::repeat_byte(0x52);
        let message = Message::new(core::array::from_fn(|i| (i * 5) as u8));
        let start = Node::repeat_byte(0xff);
        let mut candidates = [start; WIDTH];
        for i in 1..WIDTH {
            candidates[i] = next_randomizer(candidates[i - 1]);
        }
        assert_eq!(candidates[1], Node::ZERO);
        assert_eq!(
            MessageBatch::new(&key, &message).digests(candidates),
            candidates.map(|rho| message_digest(&key, &message, &rho.0))
        );
        let mut rho = start;
        let (n, expected) = (0..100_000)
            .find_map(|i| {
                let digest = message_digest(&key, &message, &rho.0);
                let index = digest_index(&digest);
                let current = rho;
                rho = next_randomizer(rho);
                (index >> (LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + KEPT_HEIGHT as u32) == 0)
                    .then_some((i, (current, digest, index)))
            })
            .unwrap();
        let width = WIDTH as u64;
        for limit in [0, width - 1, width, width + 1, n, n + 1, n + width] {
            assert_eq!(
                find_randomizer(&key, &message, start, limit),
                (limit > n).then_some(expected)
            );
        }
    }
}
