//! Deterministic signing kernels, independent of the executor's worker order.

#![cfg_attr(not(feature = "parallel"), allow(dead_code))]

use crate::{
    SignError, Signature,
    hash::{HashContext, message_digest, truncate},
    params::{
        FORS_BYTES, FORS_HEIGHT, FORS_OPENING_BYTES, FORS_TREES, LAYER_HEIGHTS, MAX_TREE_HEIGHT,
        NODE_BYTES, WOTS_BYTES, WOTS_CHAINS,
    },
    signing::{expand_key, randomizer},
    tree::{TopTree, TreeKind},
    wots,
};
use alloy_primitives::{B128, B256};

pub(crate) const TOP_LEAVES: usize = 1 << MAX_TREE_HEIGHT;
pub(crate) const SUBTREE_HEIGHT: u32 = 4;
pub(crate) const LOWER_SUBTREES: usize = 16;
pub(crate) const COUNTERS_PER_TASK: u64 = 64;

pub(crate) struct SigningPlan {
    pub(crate) rho: B128,
    pub(crate) digest: [u8; 34],
    pub(crate) layers: [(u64, u32); 3],
}

pub(crate) fn layer_keys(digest: &[u8; 34]) -> [(u64, u32); 3] {
    let tree_index = u32::from_be_bytes([0, digest[30], digest[31], digest[32]]) & ((1 << 18) - 1);
    let mut index = u64::from((tree_index << 8) | u32::from(digest[33]));
    let mut layers = [(0, 0); 3];
    let mut layer = 0;
    while layer < LAYER_HEIGHTS.len() {
        let leaf = crate::params::take_layer(&mut index, LAYER_HEIGHTS[layer]);
        layers[layer] = (index, leaf);
        layer += 1;
    }
    layers
}

pub(crate) fn plan(seed: &B256, message: &B256, public_key: &B256) -> SigningPlan {
    let (pk_seed, sk_prf) = expand_key(seed);
    let rho = randomizer(&sk_prf, &pk_seed, message);
    let digest = message_digest(public_key, message, &rho.0);
    let layers = layer_keys(&digest);
    SigningPlan {
        rho,
        digest,
        layers,
    }
}

pub(crate) fn counter_window(start: u64, limit: u64, workers: usize) -> (u64, usize) {
    // Amortize ordered-search synchronization while retaining small stealable chunks.
    let chunks = workers.saturating_mul(256).max(1);
    let window = (chunks as u64).saturating_mul(COUNTERS_PER_TASK);
    let end = start.saturating_add(window).min(limit);
    let count = (end - start).div_ceil(COUNTERS_PER_TASK) as usize;
    (end, count)
}

pub(crate) fn counter_chunk(start: u64, end: u64, chunk: usize) -> (u64, u64) {
    let first = start + chunk as u64 * COUNTERS_PER_TASK;
    let last = first.saturating_add(COUNTERS_PER_TASK).min(end);
    (first, last)
}

pub(crate) fn top_leaf(public_key: &B256, seed: &B256, index: u32) -> B128 {
    let mut address = HashContext::new(public_key);
    address.set_tree(2, 0);
    wots::public_leaf(&mut address, seed, index)
}

pub(crate) fn top_from_leaves(public_key: &B256, leaves: [B128; TOP_LEAVES]) -> TopTree {
    let mut address = HashContext::new(public_key);
    address.set_tree(2, 0);
    let mut nodes = [B128::ZERO; 2 * TOP_LEAVES];
    let mut index = 0;
    while index < TOP_LEAVES {
        nodes[TOP_LEAVES + index] = leaves[index];
        index += 1;
    }
    let mut width = TOP_LEAVES / 2;
    let mut height = 0;
    while height < MAX_TREE_HEIGHT {
        height += 1;
        let mut index = 0;
        while index < width {
            let at = width + index;
            nodes[at] = crate::tree::tree_parent(
                &mut address,
                TreeKind::Xmss,
                height as u32,
                index as u32,
                &nodes[2 * at],
                &nodes[2 * at + 1],
            );
            index += 1;
        }
        width >>= 1;
    }
    TopTree { nodes }
}

pub(crate) fn xmss_subtree(
    public_key: &B256,
    seed: &B256,
    layer: u32,
    tree_id: u64,
    index: u32,
    target: u32,
) -> (B128, [B128; MAX_TREE_HEIGHT]) {
    let mut address = HashContext::new(public_key);
    address.set_tree(layer, tree_id);
    let mut path = [B128::ZERO; MAX_TREE_HEIGHT];
    let (root, _) = crate::tree::build_subtree(
        &mut address,
        seed,
        TreeKind::Xmss,
        (SUBTREE_HEIGHT, index),
        target,
        &mut path,
    );
    (root, path)
}

pub(crate) fn xmss_finish(
    public_key: &B256,
    layer: u32,
    tree_id: u64,
    roots: [B128; LOWER_SUBTREES],
    target: u32,
    mut path: [B128; MAX_TREE_HEIGHT],
) -> (B128, [B128; MAX_TREE_HEIGHT]) {
    let mut address = HashContext::new(public_key);
    address.set_tree(layer, tree_id);
    let mut nodes = [B128::ZERO; 2 * LOWER_SUBTREES];
    let mut index = 0;
    while index < LOWER_SUBTREES {
        nodes[LOWER_SUBTREES + index] = roots[index];
        index += 1;
    }
    path[SUBTREE_HEIGHT as usize] = roots[((target >> SUBTREE_HEIGHT) ^ 1) as usize];
    let mut width = LOWER_SUBTREES / 2;
    let mut height = SUBTREE_HEIGHT + 1;
    while width > 0 {
        let mut index = 0;
        while index < width {
            let at = width + index;
            nodes[at] = crate::tree::tree_parent(
                &mut address,
                TreeKind::Xmss,
                height,
                index as u32,
                &nodes[2 * at],
                &nodes[2 * at + 1],
            );
            index += 1;
        }
        if width > 1 {
            path[height as usize] = nodes[width + ((target >> height) ^ 1) as usize];
        }
        width >>= 1;
        height += 1;
    }
    (nodes[1], path)
}

pub(crate) fn fors_tree(
    public_key: &B256,
    seed: &B256,
    tree_id: u64,
    key_pair: u32,
    digest: &[u8; 34],
    tree_index: usize,
) -> (B128, [u8; FORS_OPENING_BYTES]) {
    let mut address = HashContext::new(public_key);
    address.set_tree(0, tree_id);
    let bit = tree_index * FORS_HEIGHT as usize;
    let at = bit / 8;
    let field = u32::from_be_bytes([0, digest[at], digest[at + 1], digest[at + 2]]);
    let selected = (field >> (24 - FORS_HEIGHT - (bit % 8) as u32)) & ((1 << FORS_HEIGHT) - 1);
    let mut path = [B128::ZERO; FORS_HEIGHT as usize];
    let (root, secret) = crate::tree::build_tree(
        &mut address,
        seed,
        TreeKind::Fors {
            tree_index: tree_index as u32,
            key_pair,
        },
        FORS_HEIGHT,
        selected,
        &mut path,
    );
    let mut opening = [0; FORS_OPENING_BYTES];
    opening[..NODE_BYTES].copy_from_slice(secret.as_slice());
    crate::signature::write_nodes(&mut opening[NODE_BYTES..], &path);
    (root, opening)
}

pub(crate) fn fors_finish(
    public_key: &B256,
    tree_id: u64,
    key_pair: u32,
    trees: [(B128, [u8; FORS_OPENING_BYTES]); FORS_TREES],
) -> (B128, [u8; FORS_BYTES]) {
    let mut address = HashContext::new(public_key);
    address.set_tree(0, tree_id);
    address.set_domain(4, key_pair);
    let mut roots = address.accumulator();
    let mut serialized = [0; FORS_BYTES];
    let mut index = 0;
    while index < FORS_TREES {
        roots.update(trees[index].0);
        serialized[index * FORS_OPENING_BYTES..(index + 1) * FORS_OPENING_BYTES]
            .copy_from_slice(&trees[index].1);
        index += 1;
    }
    (truncate(roots.finalize()), serialized)
}

pub(crate) fn finish_signature(
    rho: &B128,
    fors: &[u8; FORS_BYTES],
    signatures: &[(bool, [u8; WOTS_BYTES]); 3],
    paths: &[[B128; MAX_TREE_HEIGHT]; 3],
) -> Result<Signature, SignError> {
    let mut serialized = Signature::ZERO;
    serialized[..NODE_BYTES].copy_from_slice(rho.as_slice());
    serialized[NODE_BYTES..NODE_BYTES + FORS_BYTES].copy_from_slice(fors);
    let mut offset = NODE_BYTES + FORS_BYTES;
    let mut layer = 0;
    while layer < LAYER_HEIGHTS.len() {
        if !signatures[layer].0 {
            return Err(SignError::CounterExhausted { layer: layer as u8 });
        }
        let layer_bytes = WOTS_BYTES + LAYER_HEIGHTS[layer] as usize * NODE_BYTES;
        let output = &mut serialized[offset..offset + layer_bytes];
        output[..WOTS_BYTES].copy_from_slice(&signatures[layer].1);
        crate::signature::write_nodes(&mut output[WOTS_BYTES..], &paths[layer]);
        offset += layer_bytes;
        layer += 1;
    }
    Ok(serialized)
}

pub(crate) fn find_encoding_range(
    address: &mut HashContext,
    message: &B128,
    start: u64,
    end: u64,
) -> Option<(u64, [u8; WOTS_CHAINS])> {
    let mut counter = start;
    while counter < end {
        if let Some(digits) =
            wots::codeword(&address.encode(message, &(counter as u32).to_be_bytes()))
        {
            return Some((counter, digits));
        }
        counter += 1;
    }
    None
}

pub(crate) fn wots_chains(
    address: &mut HashContext,
    seed: &B256,
    key_pair: u32,
    digits: &[u8; WOTS_CHAINS],
    counter: u32,
    output: &mut [u8],
) {
    output[..4].copy_from_slice(&counter.to_be_bytes());
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        let node = wots::chain_start(address, seed, key_pair, chain as u32);
        let node = wots::walk_chain(address, chain as u32, 0, digits[chain], node);
        output[4 + chain * NODE_BYTES..4 + (chain + 1) * NODE_BYTES]
            .copy_from_slice(node.as_slice());
        chain += 1;
    }
}
