//! Shared layer-index operation used by the current profile.

#[inline(always)]
pub(crate) const fn take_layer(index: &mut u64, height: u32) -> u32 {
    let leaf = (*index & ((1 << height) - 1)) as u32;
    *index >>= height;
    leaf
}
