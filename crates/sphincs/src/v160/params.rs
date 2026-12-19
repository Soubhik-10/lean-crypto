//! Parameters of leanSPHINCS 160-v1's standard profile.

pub(crate) const NODE_BYTES: usize = 20;
pub(crate) const FORS_TREES: usize = 17;
pub(crate) const FORS_HEIGHT: u32 = 10;
pub(crate) const WOTS_CHAINS: usize = 40;
pub(crate) const CHAIN_END: u8 = 15;
pub(crate) const TARGET_SUM: u16 = 375;
pub(crate) const LAYER_HEIGHTS: [u32; 3] = [5, 5, 20];
pub(crate) const KEPT_HEIGHT: usize = 10;
pub(crate) const MAX_TREE_HEIGHT: usize = LAYER_HEIGHTS[2] as usize;
pub(crate) const FORS_OPENING_BYTES: usize = NODE_BYTES * (FORS_HEIGHT as usize + 1);
pub(crate) const FORS_BYTES: usize = FORS_TREES * FORS_OPENING_BYTES;
pub(crate) const WOTS_BYTES: usize = 4 + WOTS_CHAINS * NODE_BYTES;
pub(crate) const SEED_TAG: &[u8; 11] = b"leanSPHINCS";
pub(crate) const CONTEXT: &[u8; 18] = b"leanSPHINCS:160-v1";
pub(crate) const FORS_DIGEST_BYTES: usize = (FORS_TREES * FORS_HEIGHT as usize).div_ceil(8);
pub(crate) const DIGEST_BYTES: usize = 32;

pub(crate) use super::super::params::take_layer;

pub(crate) fn digest_index(digest: &[u8; DIGEST_BYTES]) -> u64 {
    let tree = u32::from_be_bytes([
        digest[FORS_DIGEST_BYTES],
        digest[FORS_DIGEST_BYTES + 1],
        digest[FORS_DIGEST_BYTES + 2],
        digest[FORS_DIGEST_BYTES + 3],
    ]) & ((1 << (LAYER_HEIGHTS[1] + LAYER_HEIGHTS[2])) - 1);
    let leaf = u32::from(digest[FORS_DIGEST_BYTES + 4]) & ((1 << LAYER_HEIGHTS[0]) - 1);
    u64::from((tree << LAYER_HEIGHTS[0]) | leaf)
}
