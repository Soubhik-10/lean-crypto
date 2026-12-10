//! Parameters of the pinned leanSPHINCS configuration.

pub(crate) const NODE_BYTES: usize = 18;
pub(crate) const FORS_TREES: usize = 28;
pub(crate) const FORS_HEIGHT: u32 = 10;
pub(crate) const WOTS_CHAINS: usize = 72;
pub(crate) const CHAIN_END: u8 = 3;
pub(crate) const TARGET_SUM: u16 = 142;
pub(crate) const LAYER_HEIGHTS: [u32; 3] = [8, 8, 10];
pub(crate) const MAX_TREE_HEIGHT: usize = LAYER_HEIGHTS[2] as usize;
pub(crate) const FORS_OPENING_BYTES: usize = NODE_BYTES * (FORS_HEIGHT as usize + 1);
pub(crate) const FORS_BYTES: usize = FORS_TREES * FORS_OPENING_BYTES;
pub(crate) const WOTS_BYTES: usize = 4 + WOTS_CHAINS * NODE_BYTES;
pub(crate) const SEED_TAG: &[u8; 11] = b"leanSPHINCS";
pub(crate) const CONTEXT: &[u8; 40] = b"leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142";
pub(crate) const FORS_DIGEST_BYTES: usize = (FORS_TREES * FORS_HEIGHT as usize).div_ceil(8);
pub(crate) const DIGEST_BYTES: usize = FORS_DIGEST_BYTES + 4;

// Shared by signing, verification and the test-only boundary exporter.
#[inline(always)]
pub(crate) fn take_layer(index: &mut u64, height: u32) -> u32 {
    let leaf = (*index & ((1 << height) - 1)) as u32;
    *index >>= height;
    leaf
}
