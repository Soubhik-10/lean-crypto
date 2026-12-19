//! Existing leanSPHINCS SIMD implementation used as the benchmark reference.

use super::Node;
const NODE_BYTES: usize = 18;
#[cfg(test)]
const NODE_INPUT_BYTES: usize = 58;
#[cfg(test)]
const PARENT_INPUT_BYTES: usize = 76;
#[allow(dead_code, unused_imports)]
#[path = "../../../sphincs/src/hash/batch.rs"]
mod implementation;

pub(super) const WIDTH: usize = implementation::WIDTH;

pub(super) fn hash<const N: usize>(inputs: [[u8; N]; WIDTH]) -> [Node; WIDTH] {
    implementation::hash(inputs)
}
