//! FORS signing and public-key recovery from serialized tree openings.

#[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
use super::hash::VERIFY_BATCH_WIDTH as WIDTH;
use super::{
    Node,
    hash::{HashContext, truncate},
    params::{DIGEST_BYTES, FORS_HEIGHT, FORS_OPENING_BYTES, FORS_TREES, NODE_BYTES},
    signature::Reader,
};
use alloy_primitives::{B256, Keccak256};

// FIPS 205 address domains for FORS nodes and root compression.
const FORS_TREE: u32 = 3;
const FORS_PUBLIC_KEY: u32 = 4;
#[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
const FORS_PRF: u32 = 6;

pub(crate) fn recover_fors(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    digest: &[u8; DIGEST_BYTES],
    key_pair: u32,
) -> Option<Node> {
    address.set_domain(FORS_PUBLIC_KEY, key_pair);
    let mut roots = address.accumulator();
    address.set_domain(FORS_TREE, key_pair);
    recover_trees(address, reader, digest, &mut roots)?;
    Some(truncate(roots.finalize()))
}

const fn leaf_position(digest: &[u8; DIGEST_BYTES], tree_index: usize) -> u32 {
    let bit = tree_index * FORS_HEIGHT as usize;
    let at = bit / 8;
    let field = u32::from_be_bytes([0, digest[at], digest[at + 1], digest[at + 2]]);
    let leaf = (field >> (24 - FORS_HEIGHT - (bit % 8) as u32)) & ((1 << FORS_HEIGHT) - 1);
    // FORS node indices count across all trees at each height.
    ((tree_index as u32) << FORS_HEIGHT) | leaf
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
fn recover_trees(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    digest: &[u8; DIGEST_BYTES],
    roots: &mut Keccak256,
) -> Option<()> {
    let mut tree_index = 0;
    while tree_index < FORS_TREES {
        let position = leaf_position(digest, tree_index);
        address.set_position(0, position);
        let node = address.hash_node(reader.take()?);
        roots.update(super::tree::climb(
            address,
            reader,
            position,
            FORS_HEIGHT,
            node,
        )?);
        tree_index += 1;
    }
    Some(())
}

// Independent FORS openings use the target's SIMD width. Compress their roots
// in the same order as the serialized openings.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn recover_trees(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    digest: &[u8; DIGEST_BYTES],
    roots: &mut Keccak256,
) -> Option<()> {
    use super::hash::VERIFY_BATCH_WIDTH;

    const BATCH_BYTES: usize = FORS_OPENING_BYTES * VERIFY_BATCH_WIDTH;

    let mut addresses = core::array::from_fn(|_| address.clone());
    let mut tree_index = 0;
    while tree_index < FORS_TREES {
        // The 17th opening in 160-v1 does not fill a SIMD group.
        #[cfg(feature = "v160")]
        if FORS_TREES - tree_index < VERIFY_BATCH_WIDTH {
            let position = leaf_position(digest, tree_index);
            address.set_position(0, position);
            let node = address.hash_node(reader.take()?);
            roots.update(super::tree::climb(
                address,
                reader,
                position,
                FORS_HEIGHT,
                node,
            )?);
            tree_index += 1;
            continue;
        }
        let openings = reader
            .take::<BATCH_BYTES>()?
            .as_chunks::<FORS_OPENING_BYTES>()
            .0
            .first_chunk::<VERIFY_BATCH_WIDTH>()?;
        let positions = core::array::from_fn(|lane| leaf_position(digest, tree_index + lane));
        let nodes = recover_batch(&mut addresses, openings, positions);
        super::hash::append_nodes(roots, &nodes);
        tree_index += VERIFY_BATCH_WIDTH;
    }
    Some(())
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn recover_batch(
    addresses: &mut [HashContext; super::hash::VERIFY_BATCH_WIDTH],
    openings: &[[u8; FORS_OPENING_BYTES]; super::hash::VERIFY_BATCH_WIDTH],
    mut positions: [u32; super::hash::VERIFY_BATCH_WIDTH],
) -> [Node; super::hash::VERIFY_BATCH_WIDTH] {
    HashContext::set_positions(addresses, 0, positions);
    let first =
        core::array::from_fn(|lane| Node::new(openings[lane].as_chunks::<NODE_BYTES>().0[0]));
    let mut nodes = HashContext::hash_nodes(addresses, first);
    let mut level = 0;
    while level < FORS_HEIGHT {
        level += 1;
        let parents = core::array::from_fn(|lane| positions[lane] >> 1);
        HashContext::set_positions(addresses, level, parents);
        let siblings = core::array::from_fn(|lane| {
            Node::new(openings[lane].as_chunks::<NODE_BYTES>().0[level as usize])
        });
        nodes = HashContext::hash_parents(addresses, &nodes, siblings, positions);
        positions = parents;
    }
    nodes
}

// Each lane walks a different FORS tree in leaf order. All trees have the same
// height, so the same levels are ready to merge in every lane.
#[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
fn sign_batch(
    address: &mut HashContext,
    seed: &B256,
    digest: &[u8; DIGEST_BYTES],
    key_pair: u32,
    first: usize,
    openings: &mut [[u8; FORS_OPENING_BYTES]; WIDTH],
) -> [Node; WIDTH] {
    let bases = core::array::from_fn(|lane| ((first + lane) as u32) << FORS_HEIGHT);
    let targets = core::array::from_fn::<_, WIDTH, _>(|lane| leaf_position(digest, first + lane));
    address.set_domain(FORS_PRF, key_pair);
    let mut readers = bases.map(|base| {
        address.set_position(0, base);
        address.secrets(seed)
    });
    address.set_domain(FORS_TREE, key_pair);
    let mut addresses = core::array::from_fn(|_| address.clone());
    let mut stack = [[Node::ZERO; WIDTH]; FORS_HEIGHT as usize + 1];
    for leaf in 0..1 << FORS_HEIGHT {
        let mut positions = bases.map(|base| base + leaf);
        let values = core::array::from_fn(|lane| {
            let secret = Node::new(readers[lane].take());
            if positions[lane] == targets[lane] {
                openings[lane][..NODE_BYTES].copy_from_slice(secret.as_slice());
            }
            secret
        });
        HashContext::set_positions(&mut addresses, 0, positions);
        let mut nodes = HashContext::hash_nodes(&mut addresses, values);
        let mut height = 0;
        while height < FORS_HEIGHT && positions[0] & 1 == 1 {
            let left = &stack[height as usize];
            let parents = positions.map(|index| index >> 1);
            for lane in 0..WIDTH {
                let target = targets[lane] >> height;
                if parents[lane] == target >> 1 {
                    let sibling = if target & 1 == 0 {
                        nodes[lane]
                    } else {
                        left[lane]
                    };
                    let offset = (height as usize + 1) * NODE_BYTES;
                    openings[lane][offset..offset + NODE_BYTES].copy_from_slice(sibling.as_slice());
                }
            }
            height += 1;
            HashContext::set_positions(&mut addresses, height, parents);
            nodes = HashContext::hash_parents(&mut addresses, &nodes, *left, positions);
            positions = parents;
        }
        stack[height as usize] = nodes;
    }
    stack[FORS_HEIGHT as usize]
}

pub(crate) fn sign(
    address: &mut HashContext,
    seed: &B256,
    digest: &[u8; DIGEST_BYTES],
    key_pair: u32,
    output: &mut [u8],
) -> Node {
    address.set_domain(FORS_PUBLIC_KEY, key_pair);
    let mut roots = address.accumulator();
    let mut tree_index = 0;
    #[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
    if NODE_BYTES == 20 {
        let openings = output.as_chunks_mut::<FORS_OPENING_BYTES>().0;
        for group in openings.as_chunks_mut::<WIDTH>().0 {
            let nodes = sign_batch(address, seed, digest, key_pair, tree_index, group);
            super::hash::append_nodes(&mut roots, &nodes);
            tree_index += WIDTH;
        }
    }
    // The last 160-v1 tree and all trees on scalar targets use the serial builder.
    while tree_index < FORS_TREES {
        let bit = tree_index * FORS_HEIGHT as usize;
        let at = bit / 8;
        let field = u32::from_be_bytes([0, digest[at], digest[at + 1], digest[at + 2]]);
        let selected = (field >> (24 - FORS_HEIGHT - (bit % 8) as u32)) & ((1 << FORS_HEIGHT) - 1);
        let mut path = [Node::ZERO; FORS_HEIGHT as usize];
        address.set_domain(6, key_pair);
        address.set_position(0, (tree_index as u32) << FORS_HEIGHT);
        let secrets = address.secrets(seed);
        let (root, secret) = super::tree::build_tree(
            address,
            seed,
            super::tree::TreeKind::Fors {
                tree_index: tree_index as u32,
                key_pair,
                secrets,
            },
            FORS_HEIGHT,
            selected,
            &mut path,
        );
        let opening =
            &mut output[tree_index * FORS_OPENING_BYTES..(tree_index + 1) * FORS_OPENING_BYTES];
        opening[..NODE_BYTES].copy_from_slice(secret.as_slice());
        super::signature::write_nodes(&mut opening[NODE_BYTES..], &path);
        roots.update(root);
        tree_index += 1;
    }
    truncate(roots.finalize())
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2", feature = "v160"))]
#[test]
fn openings_and_root_match_serial_trees() {
    let seed = B256::repeat_byte(0x42);
    let mut address = HashContext::new(&super::PublicKey::repeat_byte(0xa5));
    address.set_tree(0, 0x123456);
    // Select the first and last leaf, then mixed paths, including the unpaired tree.
    for fill in [0, 0xff, 0x96] {
        let digest = [fill; DIGEST_BYTES];
        let mut actual = [0; super::params::FORS_BYTES];
        let root = sign(&mut address, &seed, &digest, 15, &mut actual);
        address.set_domain(FORS_PUBLIC_KEY, 15);
        let mut roots = address.accumulator();
        for (i, opening) in actual.chunks_exact(FORS_OPENING_BYTES).enumerate() {
            let mut path = [Node::ZERO; FORS_HEIGHT as usize];
            address.set_domain(FORS_PRF, 15);
            address.set_position(0, (i as u32) << FORS_HEIGHT);
            let kind = super::tree::TreeKind::Fors {
                tree_index: i as u32,
                key_pair: 15,
                secrets: address.secrets(&seed),
            };
            let leaf = leaf_position(&digest, i) & ((1 << FORS_HEIGHT) - 1);
            let (node, secret) =
                super::tree::build_tree(&mut address, &seed, kind, FORS_HEIGHT, leaf, &mut path);
            let mut reader = Reader::new(opening);
            assert_eq!(reader.take(), Some(&secret.0));
            for sibling in path {
                assert_eq!(reader.take(), Some(&sibling.0));
            }
            assert!(reader.is_empty());
            roots.update(node);
        }
        assert_eq!(root, truncate(roots.finalize()));
    }
}
