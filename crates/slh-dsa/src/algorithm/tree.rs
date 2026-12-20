//! One-pass tree construction and authentication paths for both FORS and XMSS.

use super::hash::{Address, Hashes};

const MAX_HEIGHT: usize = 14;

impl<const N: usize> Hashes<N> {
    // The FORS tree number is part of the global index. XMSS starts at index zero.
    // A leaf callback can save the selected secret or WOTS signature as it goes.
    pub(super) fn build(
        &self,
        tree: Address,
        height: usize,
        target: usize,
        auth: &mut [u8],
        mut leaf: impl FnMut(usize) -> [u8; N],
    ) -> [u8; N] {
        let mut stack = [[0; N]; MAX_HEIGHT + 1];
        let start = (target >> height) << height;
        for i in start..start + (1 << height) {
            let mut node = leaf(i);
            let mut index = i;
            let mut level = 0;
            // A right child completes its parent. The left child is on the stack.
            while level < height && index & 1 == 1 {
                index >>= 1;
                let left = &stack[level];
                if !auth.is_empty() && index == target >> (level + 1) {
                    let sibling = if (target >> level) & 1 == 0 {
                        &node
                    } else {
                        left
                    };
                    auth[level * N..][..N].copy_from_slice(sibling);
                }
                level += 1;
                node = self.parent(tree.position(level, index), left, &node);
            }
            stack[level] = node;
        }
        stack[height]
    }

    pub(super) fn climb(
        &self,
        tree: Address,
        mut index: usize,
        mut node: [u8; N],
        auth: &[u8],
    ) -> [u8; N] {
        for (level, sibling) in auth.chunks_exact(N).enumerate() {
            let (left, right) = if index & 1 == 0 {
                (node.as_slice(), sibling)
            } else {
                (sibling, node.as_slice())
            };
            index >>= 1;
            node = self.parent(tree.position(level + 1, index), left, right);
        }
        node
    }
}
