//! Signature verification across the FORS key and three hypertree layers.

use crate::{
    Message, Node, PublicKey,
    fors::recover_fors,
    hash::{HashContext, message_digest},
    params::{FORS_DIGEST_BYTES, LAYER_HEIGHTS},
    signature::Reader,
    tree::climb,
    wots::recover_wots,
};

// FIPS 205 address domain for hypertree nodes.
const HYPERTREE: u32 = 2;

pub(super) fn recover_root(
    public_key: &PublicKey,
    message: &Message,
    bytes: &[u8],
) -> Option<Node> {
    let mut reader = Reader::new(bytes);
    let digest = message_digest(public_key, message, reader.take()?);
    // FIPS 205 Algorithm 19 discards the six unused high bits of the tree field.
    let tree = u32::from_be_bytes([
        0,
        digest[FORS_DIGEST_BYTES],
        digest[FORS_DIGEST_BYTES + 1],
        digest[FORS_DIGEST_BYTES + 2],
    ]) & ((1 << 18) - 1);
    let leaf = u32::from(digest[FORS_DIGEST_BYTES + 3]);
    let mut index = u64::from((tree << 8) | leaf);
    let mut address = HashContext::new(public_key);
    address.set_tree(0, u64::from(tree));
    let mut node = recover_fors(&mut address, &mut reader, &digest, leaf)?;

    // Keep the three fallible layer calls outside a loop so the Rust-to-Lean
    // translation retains each early rejection as ordinary function control flow.
    node = recover_layer(
        &mut address,
        &mut reader,
        &mut index,
        0,
        LAYER_HEIGHTS[0],
        node,
    )?;
    node = recover_layer(
        &mut address,
        &mut reader,
        &mut index,
        1,
        LAYER_HEIGHTS[1],
        node,
    )?;
    node = recover_layer(
        &mut address,
        &mut reader,
        &mut index,
        2,
        LAYER_HEIGHTS[2],
        node,
    )?;
    reader.is_empty().then_some(node)
}

#[inline(always)]
fn recover_layer(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    index: &mut u64,
    layer: u32,
    height: u32,
    node: Node,
) -> Option<Node> {
    let leaf = crate::params::take_layer(index, height);
    address.set_tree(layer, *index);
    let node = recover_wots(address, reader, leaf, node)?;
    address.set_domain(HYPERTREE, 0);
    climb(address, reader, leaf, height, node)
}
