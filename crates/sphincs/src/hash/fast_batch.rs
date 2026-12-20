//! Experimental runtime-dispatched backend for the 160-v1 parameter set.

use super::{NODE_BYTES, Node};
#[cfg(test)]
use super::{NODE_INPUT_BYTES, PARENT_INPUT_BYTES};

#[allow(unsafe_code)]
#[path = "avx512.rs"]
mod avx512;
#[path = "batch.rs"]
mod fallback;

cpufeatures::new!(avx512_available, "avx2", "avx512f", "avx512vl");

// Native AVX-512 builds already optimize the existing four-lane backend well.
const USE_WIDE: bool = NODE_BYTES == 20
    && !cfg!(all(
        target_feature = "avx2",
        target_feature = "avx512f",
        target_feature = "avx512vl"
    ));
pub(crate) const WIDTH: usize = if USE_WIDE { 4 } else { fallback::WIDTH };

#[inline(always)]
#[allow(unsafe_code)]
pub(super) fn hash<const N: usize>(inputs: [[u8; N]; WIDTH]) -> [Node; WIDTH] {
    if USE_WIDE && avx512_available::get() {
        let inputs = core::array::from_fn(|i| inputs[i]);
        // SAFETY: CPU and OS register-state support are checked immediately above.
        let hashes = unsafe { avx512::hash(inputs) };
        core::array::from_fn(|i| Node::from_slice(&hashes[i][..NODE_BYTES]))
    } else {
        let mut output = [Node::ZERO; WIDTH];
        let mut start = 0;
        while start < WIDTH {
            let group = core::array::from_fn(|i| inputs[start + i]);
            let hashes = fallback::hash(group);
            output[start..start + fallback::WIDTH].copy_from_slice(&hashes);
            start += fallback::WIDTH;
        }
        output
    }
}

#[cfg(feature = "v160")]
pub(super) use fallback::{WIDTH as MESSAGE_WIDTH, Word, permute};
