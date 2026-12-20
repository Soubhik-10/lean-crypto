//! Existing leanSPHINCS SIMD implementation used as the benchmark reference.

use super::{NODE_BYTES, Node};
use lean_keccak::BATCH_WIDTH;
#[cfg(test)]
const NODE_INPUT_BYTES: usize = 62;
#[cfg(test)]
const PARENT_INPUT_BYTES: usize = 82;
#[allow(dead_code, unused_imports)]
#[path = "../../../sphincs/src/hash/batch.rs"]
mod implementation;

use implementation::WIDTH;

// Feed both implementations the same four messages, including on two-lane SSE2.
pub(super) fn hash<const N: usize>(inputs: [[u8; N]; BATCH_WIDTH]) -> [Node; BATCH_WIDTH] {
    const { assert!(BATCH_WIDTH.is_multiple_of(WIDTH)) };
    let mut result = [Node::ZERO; BATCH_WIDTH];
    for (out, group) in result
        .as_chunks_mut::<WIDTH>()
        .0
        .iter_mut()
        .zip(inputs.as_chunks::<WIDTH>().0)
    {
        *out = implementation::hash(*group);
    }
    result
}
