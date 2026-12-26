//! Streaming Merkle construction, authentication paths and top-tree caching.

use super::{
    Node,
    hash::{HashContext, SecretReader},
    params::{KEPT_HEIGHT, LAYER_HEIGHTS, MAX_TREE_HEIGHT},
    signature::Reader,
    wots,
};
use alloy_primitives::B256;

pub(crate) fn climb(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    mut position: u32,
    height: u32,
    mut node: Node,
) -> Option<Node> {
    let mut level = 0;
    while level < height {
        level += 1;
        address.set_position(level, position >> 1);
        node = address.hash_parent(&node, reader.take()?, position & 1 != 0);
        position >>= 1;
    }
    Some(node)
}

const HYPERTREE: u32 = 2;
const FORS_TREE: u32 = 3;
const TOP_LEAVES: usize = 1 << KEPT_HEIGHT;

#[expect(
    clippy::large_enum_variant,
    reason = "one stack-owned SHAKE reader per FORS tree, borrowed throughout recursion"
)]
pub(crate) enum TreeKind {
    Xmss,
    Fors {
        tree_index: u32,
        key_pair: u32,
        secrets: SecretReader,
    },
}

fn tree_leaf(
    address: &mut HashContext,
    seed: &B256,
    kind: &mut TreeKind,
    index: u32,
) -> (Node, Node) {
    match kind {
        TreeKind::Xmss => (wots::public_leaf(address, seed, index), Node::ZERO),
        TreeKind::Fors {
            tree_index,
            key_pair,
            secrets,
        } => {
            let secret = Node::new(secrets.take());
            address.set_domain(FORS_TREE, *key_pair);
            address.set_position(0, (*tree_index << super::params::FORS_HEIGHT) | index);
            (address.hash_node(&secret.0), secret)
        }
    }
}

fn tree_parent(
    address: &mut HashContext,
    kind: &TreeKind,
    height: u32,
    index: u32,
    left: &Node,
    right: &Node,
) -> Node {
    match kind {
        TreeKind::Xmss => {
            address.set_domain(HYPERTREE, 0);
            address.set_position(height, index);
        }
        TreeKind::Fors {
            tree_index,
            key_pair,
            ..
        } => {
            address.set_domain(FORS_TREE, *key_pair);
            address.set_position(
                height,
                (*tree_index << (super::params::FORS_HEIGHT - height)) | index,
            );
        }
    }
    address.hash_parent(left, &right.0, false)
}

// Visit both children before their parent, with recursion bounded by the
// production tree heights (at most MAX_TREE_HEIGHT).
fn build_subtree(
    address: &mut HashContext,
    seed: &B256,
    kind: &mut TreeKind,
    position: (u32, u32),
    target: u32,
    path: &mut [Node],
) -> (Node, Node) {
    let (height, index) = position;
    let (node, selected_secret) = if height == 0 {
        let (leaf, secret) = tree_leaf(address, seed, kind, index);
        (leaf, if index == target { secret } else { Node::ZERO })
    } else {
        let child_height = height - 1;
        let (left, left_secret) =
            build_subtree(address, seed, kind, (child_height, index * 2), target, path);
        let (right, right_secret) = build_subtree(
            address,
            seed,
            kind,
            (child_height, index * 2 + 1),
            target,
            path,
        );
        let node = tree_parent(address, kind, height, index, &left, &right);
        let secret = if (target >> child_height) & 1 == 0 {
            left_secret
        } else {
            right_secret
        };
        (node, secret)
    };
    if index == (target >> height) ^ 1
        && let Some(sibling) = path.get_mut(height as usize)
    {
        *sibling = node;
    }
    (node, selected_secret)
}

#[inline(always)]
pub(crate) fn build_tree(
    address: &mut HashContext,
    seed: &B256,
    mut kind: TreeKind,
    height: u32,
    target: u32,
    path: &mut [Node],
) -> (Node, Node) {
    build_subtree(address, seed, &mut kind, (height, 0), target, path)
}

pub(crate) fn build_xmss(
    address: &mut HashContext,
    seed: &B256,
    height: u32,
    target: u32,
    path: &mut [Node],
    #[cfg(feature = "v160-parallel")] pool: Option<&rayon_core::ThreadPool>,
) -> Node {
    #[cfg(feature = "v160-parallel")]
    if let Some(pool) = pool {
        return pool.install(|| fork_xmss(address, seed, (height, 0), target, path));
    }
    build_tree(address, seed, TreeKind::Xmss, height, target, path).0
}

// Split each 32-leaf lower tree into four eight-leaf tasks. Only the child
// containing the target writes the lower authentication path. The parent
// records the opposite root once both children have completed.
#[cfg(feature = "v160-parallel")]
fn fork_xmss(
    address: &mut HashContext,
    seed: &B256,
    position: (u32, u32),
    target: u32,
    path: &mut [Node],
) -> Node {
    let (height, index) = position;
    if height <= 3 {
        return build_subtree(address, seed, &mut TreeKind::Xmss, position, target, path).0;
    }
    let child = height - 1;
    let right_target = (target >> child) & 1 != 0;
    let (left_path, right_path) = path.split_at_mut(if right_target { 0 } else { path.len() });
    let mut other = address.clone();
    let (left, right) = rayon_core::join(
        || fork_xmss(address, seed, (child, 2 * index), target, left_path),
        || fork_xmss(&mut other, seed, (child, 2 * index + 1), target, right_path),
    );
    if let Some(sibling) = path.get_mut(child as usize) {
        *sibling = if right_target { left } else { right };
    }
    tree_parent(address, &TreeKind::Xmss, height, index, &left, &right)
}

// Above the kept subtree, the leftmost branch uses SHAKE-derived right siblings.
pub(crate) fn top_root(
    address: &mut HashContext,
    seed: &B256,
    mut root: Node,
) -> (Node, [Node; MAX_TREE_HEIGHT - KEPT_HEIGHT]) {
    address.set_domain(8, 0);
    let mut reader = address.secrets(seed);
    let mut surrogates = [Node::ZERO; MAX_TREE_HEIGHT - KEPT_HEIGHT];
    address.set_domain(HYPERTREE, 0);
    let mut i = 0;
    while i < surrogates.len() {
        surrogates[i] = Node::new(reader.take());
        address.set_position((KEPT_HEIGHT + i + 1) as u32, 0);
        root = address.hash_parent(&root, &surrogates[i].0, false);
        i += 1;
    }
    (root, surrogates)
}

// Public nodes only. Retaining every level lets signing select a path after H_msg
// derives the leaf index from the public root.
pub(crate) struct TopTree {
    nodes: [Node; 2 * TOP_LEAVES],
    surrogates: [Node; MAX_TREE_HEIGHT - KEPT_HEIGHT],
}

impl TopTree {
    pub(crate) fn new(address: &mut HashContext, seed: &B256) -> Self {
        address.set_tree((LAYER_HEIGHTS.len() - 1) as u32, 0);
        let mut nodes = [Node::ZERO; 2 * TOP_LEAVES];
        let mut index = 0;
        while index < TOP_LEAVES {
            nodes[TOP_LEAVES + index] = wots::public_leaf(address, seed, index as u32);
            index += 1;
        }
        let mut width = TOP_LEAVES / 2;
        let mut height = 0;
        while height < KEPT_HEIGHT {
            height += 1;
            let mut index = 0;
            while index < width {
                let at = width + index;
                address.set_domain(HYPERTREE, 0);
                address.set_position(height as u32, index as u32);
                nodes[at] = address.hash_parent(&nodes[2 * at], &nodes[2 * at + 1].0, false);
                index += 1;
            }
            width >>= 1;
        }
        let (root, surrogates) = top_root(address, seed, nodes[1]);
        nodes[1] = root;
        Self { nodes, surrogates }
    }

    pub(crate) const fn root(&self) -> Node {
        self.nodes[1]
    }

    pub(crate) fn path(&self, leaf: u32) -> [Node; MAX_TREE_HEIGHT] {
        core::array::from_fn(|level| {
            if level < KEPT_HEIGHT {
                self.nodes[((TOP_LEAVES + leaf as usize) >> level) ^ 1]
            } else {
                self.surrogates[level - KEPT_HEIGHT]
            }
        })
    }
}

#[cfg(test)]
#[test]
fn selected_wots_leaf_matches_both_lower_trees() {
    use super::{PublicKey, params::WOTS_BYTES};

    let seed = B256::repeat_byte(0x42);
    let key = PublicKey::repeat_byte(0x55);
    let message = Node::repeat_byte(0x73);
    for (layer, &height) in LAYER_HEIGHTS[..LAYER_HEIGHTS.len() - 1].iter().enumerate() {
        for target in [0, 1 << (height - 1), (1 << height) - 1] {
            let mut address = HashContext::new(&key);
            address.set_tree(layer as u32, 0x123);
            let mut reference = address.clone();
            let mut sig = [0; WOTS_BYTES];
            wots::sign(&mut address, &seed, target, &message, &mut sig, 100_000).unwrap();
            let mut root =
                wots::recover_wots(&mut address, &mut Reader::new(&sig), target, message).unwrap();
            assert_eq!(root, wots::public_leaf(&mut reference, &seed, target));
            let mut expected_path = [Node::ZERO; MAX_TREE_HEIGHT];
            let (expected, _) = build_tree(
                &mut reference,
                &seed,
                TreeKind::Xmss,
                height,
                target,
                &mut expected_path[..height as usize],
            );

            // The sibling subtrees partition all leaves except the signed one.
            let mut path = [Node::ZERO; MAX_TREE_HEIGHT];
            let mut position = target;
            for level in 0..height {
                let (sibling, _) = build_subtree(
                    &mut address,
                    &seed,
                    &mut TreeKind::Xmss,
                    (level, position ^ 1),
                    0,
                    &mut [],
                );
                path[level as usize] = sibling;
                address.set_domain(HYPERTREE, 0);
                address.set_position(level + 1, position >> 1);
                root = address.hash_parent(&root, &sibling.0, position & 1 != 0);
                position >>= 1;
            }
            assert_eq!(root, expected);
            assert_eq!(path, expected_path);
            assert_eq!(
                address.hash_node(&message.0),
                reference.hash_node(&message.0)
            );
        }
    }
}
