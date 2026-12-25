//! Keccak hashing and FIPS 205 address encoding.

use alloy_primitives::{B256, Keccak256, keccak256_uncached};
#[cfg(feature = "shared-shake")]
use lean_shake::{ExtendableOutput, Shake256, Shake256Reader, Update, XofReader};
#[cfg(not(feature = "shared-shake"))]
use sha3::{
    Shake256, Shake256Reader,
    digest::{ExtendableOutput, Update, XofReader},
};

use super::{Message, Node, PublicKey};

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sse2",
    not(feature = "fast-keccak")
))]
#[path = "hash/batch.rs"]
mod batch;
#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sse2",
    feature = "fast-keccak"
))]
#[path = "hash/fast_batch.rs"]
mod batch;

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
pub(crate) use batch::WIDTH as VERIFY_BATCH_WIDTH;

use super::params::{CONTEXT, DIGEST_BYTES, NODE_BYTES};
const PREFIX_BYTES: usize = NODE_BYTES + 22;
const NODE_INPUT_BYTES: usize = PREFIX_BYTES + NODE_BYTES;
const PARENT_INPUT_BYTES: usize = PREFIX_BYTES + 2 * NODE_BYTES;

// Every tweakable hash begins with PK.seed and FIPS 205's compressed address.
// The prefix stays in place between hashes. The tail holds the current payload.
#[derive(Clone)]
#[cfg_attr(all(target_arch = "x86_64", target_feature = "avx2"), repr(align(64)))]
pub(crate) struct HashContext([u8; PARENT_INPUT_BYTES]);

impl HashContext {
    pub(crate) fn new(public_key: &PublicKey) -> Self {
        let mut input = [0; PARENT_INPUT_BYTES];
        input[..NODE_BYTES].copy_from_slice(&public_key[..NODE_BYTES]);
        Self(input)
    }

    pub(crate) fn set_tree(&mut self, layer: u32, tree: u64) {
        self.0[NODE_BYTES] = layer as u8;
        self.0[NODE_BYTES + 1..NODE_BYTES + 9].copy_from_slice(&tree.to_be_bytes());
    }

    pub(crate) fn set_domain(&mut self, domain: u32, key_pair: u32) {
        self.0[NODE_BYTES + 9] = domain as u8;
        self.0[NODE_BYTES + 10..NODE_BYTES + 14].copy_from_slice(&key_pair.to_be_bytes());
        self.0[NODE_BYTES + 14..PREFIX_BYTES].fill(0);
    }

    pub(crate) fn set_position(&mut self, height_or_chain: u32, index_or_step: u32) {
        self.0[NODE_BYTES + 14..NODE_BYTES + 18].copy_from_slice(&height_or_chain.to_be_bytes());
        self.0[NODE_BYTES + 18..PREFIX_BYTES].copy_from_slice(&index_or_step.to_be_bytes());
    }

    fn node_input(&mut self, value: &[u8; NODE_BYTES]) -> &[u8; NODE_INPUT_BYTES] {
        self.0[PREFIX_BYTES..NODE_INPUT_BYTES].copy_from_slice(value);
        self.0.first_chunk().expect("node preimage fits")
    }

    fn parent_input(
        &mut self,
        value: &Node,
        sibling: &[u8; NODE_BYTES],
        right: bool,
    ) -> &[u8; PARENT_INPUT_BYTES] {
        let (left, right) = if right {
            (sibling, &value.0)
        } else {
            (&value.0, sibling)
        };
        self.0[PREFIX_BYTES..NODE_INPUT_BYTES].copy_from_slice(left);
        self.0[NODE_INPUT_BYTES..].copy_from_slice(right);
        &self.0
    }

    pub(crate) fn hash_node(&mut self, value: &[u8; NODE_BYTES]) -> Node {
        truncate(keccak256_uncached(self.node_input(value)))
    }

    pub(crate) fn hash_parent(
        &mut self,
        value: &Node,
        sibling: &[u8; NODE_BYTES],
        right: bool,
    ) -> Node {
        truncate(keccak256_uncached(self.parent_input(value, sibling, right)))
    }

    pub(crate) fn encode(&mut self, message: &Node, counter: &[u8; 4]) -> Node {
        const ENCODE_INPUT_BYTES: usize = NODE_INPUT_BYTES + 4;
        self.0[PREFIX_BYTES..NODE_INPUT_BYTES].copy_from_slice(message.as_slice());
        self.0[NODE_INPUT_BYTES..ENCODE_INPUT_BYTES].copy_from_slice(counter);
        truncate(keccak256_uncached(&self.0[..ENCODE_INPUT_BYTES]))
    }

    pub(crate) fn secrets(&self, seed: &B256) -> SecretReader {
        let mut hasher = Shake256::default();
        hasher.update(&self.0[..PREFIX_BYTES]);
        hasher.update(seed.as_slice());
        SecretReader(hasher.finalize_xof())
    }

    pub(crate) fn accumulator(&self) -> Keccak256 {
        let mut hasher = Keccak256::new();
        hasher.update(&self.0[..PREFIX_BYTES]);
        hasher
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
impl HashContext {
    pub(crate) fn set_positions(
        addresses: &mut [Self; VERIFY_BATCH_WIDTH],
        height: u32,
        positions: [u32; VERIFY_BATCH_WIDTH],
    ) {
        let mut lane = 0;
        while lane < VERIFY_BATCH_WIDTH {
            addresses[lane].set_position(height, positions[lane]);
            lane += 1;
        }
    }

    pub(crate) fn hash_nodes(
        addresses: &mut [Self; VERIFY_BATCH_WIDTH],
        values: [Node; VERIFY_BATCH_WIDTH],
    ) -> [Node; VERIFY_BATCH_WIDTH] {
        let mut inputs = [[0; NODE_INPUT_BYTES]; VERIFY_BATCH_WIDTH];
        let mut lane = 0;
        while lane < VERIFY_BATCH_WIDTH {
            inputs[lane] = *addresses[lane].node_input(&values[lane].0);
            lane += 1;
        }
        batch::hash(inputs)
    }

    /// Each lane walks a whole WOTS+C chain with a fixed key and chain address.
    #[cfg(all(
        feature = "v160",
        target_feature = "avx2",
        not(feature = "fast-keccak")
    ))]
    pub(crate) fn chain_ends(
        &self,
        first: usize,
        mut nodes: [Node; VERIFY_BATCH_WIDTH],
    ) -> [Node; VERIFY_BATCH_WIDTH] {
        let mut inputs = core::array::from_fn(|lane| {
            let mut address = self.clone();
            address.set_position((first + lane) as u32, 0);
            *address
                .0
                .first_chunk::<NODE_INPUT_BYTES>()
                .expect("node preimage fits")
        });
        for step in 0..super::params::CHAIN_END {
            for (input, node) in inputs.iter_mut().zip(&nodes) {
                // Only the low byte of the big-endian step can change.
                input[PREFIX_BYTES - 1] = step;
                input[PREFIX_BYTES..].copy_from_slice(node.as_slice());
            }
            nodes = batch::hash(inputs);
        }
        nodes
    }

    pub(crate) fn hash_parents(
        addresses: &mut [Self; VERIFY_BATCH_WIDTH],
        values: &[Node; VERIFY_BATCH_WIDTH],
        siblings: [Node; VERIFY_BATCH_WIDTH],
        positions: [u32; VERIFY_BATCH_WIDTH],
    ) -> [Node; VERIFY_BATCH_WIDTH] {
        let mut inputs = [[0; PARENT_INPUT_BYTES]; VERIFY_BATCH_WIDTH];
        let mut lane = 0;
        while lane < VERIFY_BATCH_WIDTH {
            inputs[lane] = *addresses[lane].parent_input(
                &values[lane],
                &siblings[lane].0,
                positions[lane] & 1 != 0,
            );
            lane += 1;
        }
        batch::hash(inputs)
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
pub(crate) fn append_nodes<const N: usize>(hasher: &mut Keccak256, nodes: &[Node; N]) {
    let mut i = 0;
    while i < N {
        hasher.update(nodes[i]);
        i += 1;
    }
}

pub(crate) fn truncate(hash: B256) -> Node {
    let mut node = [0; NODE_BYTES];
    node.copy_from_slice(&hash[..NODE_BYTES]);
    Node::new(node)
}

pub(crate) fn message_digest(
    public_key: &PublicKey,
    message: &Message,
    randomizer: &[u8; NODE_BYTES],
) -> [u8; DIGEST_BYTES] {
    let mut input = [0; 3 * NODE_BYTES + 2 + CONTEXT.len() + super::MESSAGE_BYTES];
    input[..NODE_BYTES].copy_from_slice(randomizer);
    input[NODE_BYTES..3 * NODE_BYTES].copy_from_slice(public_key.as_slice());
    input[3 * NODE_BYTES + 1] = CONTEXT.len() as u8;
    input[3 * NODE_BYTES + 2..3 * NODE_BYTES + 2 + CONTEXT.len()].copy_from_slice(CONTEXT);
    let message_start = 3 * NODE_BYTES + 2 + CONTEXT.len();
    input[message_start..message_start + super::MESSAGE_BYTES].copy_from_slice(message.as_slice());
    keccak256_uncached(input).0
}

#[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
pub(crate) mod search {
    use super::{batch::Word, *};

    impl HashContext {
        pub(crate) fn encode_batch(
            &self,
            message: &Node,
            first: u32,
        ) -> [Node; VERIFY_BATCH_WIDTH] {
            let mut frame = [0; NODE_INPUT_BYTES + 4];
            frame[..PREFIX_BYTES].copy_from_slice(&self.0[..PREFIX_BYTES]);
            frame[PREFIX_BYTES..NODE_INPUT_BYTES].copy_from_slice(message.as_slice());
            batch::hash(core::array::from_fn(|i| {
                frame[NODE_INPUT_BYTES..]
                    .copy_from_slice(&first.wrapping_add(i as u32).to_be_bytes());
                frame
            }))
        }
    }

    // Index selection needs all 32 digest bytes, so use the untruncated SIMD
    // permutation with its own native width, even under runtime dispatch.
    #[cfg(not(feature = "fast-keccak"))]
    pub(crate) const WIDTH: usize = batch::WIDTH;
    #[cfg(feature = "fast-keccak")]
    pub(crate) const WIDTH: usize = batch::MESSAGE_WIDTH;

    pub(crate) struct MessageBatch([Word; 25]);

    impl MessageBatch {
        pub(crate) fn new(key: &PublicKey, message: &Message) -> Self {
            const RATE: usize = 136;
            const START: usize = 3 * NODE_BYTES + 2 + CONTEXT.len();
            let mut block = [0; RATE];
            block[NODE_BYTES..3 * NODE_BYTES].copy_from_slice(key.as_slice());
            block[3 * NODE_BYTES + 1] = CONTEXT.len() as u8;
            block[3 * NODE_BYTES + 2..START].copy_from_slice(CONTEXT);
            block[START..START + message.len()].copy_from_slice(message.as_slice());
            block[START + message.len()] = 0x01;
            block[RATE - 1] |= 0x80;
            let mut state = [Word::new([0; WIDTH]); 25];
            for (i, word) in block.as_chunks::<8>().0.iter().enumerate() {
                state[i] = Word::new([u64::from_le_bytes(*word); WIDTH]);
            }
            Self(state)
        }

        pub(crate) fn digests(&self, candidates: [Node; WIDTH]) -> [[u8; DIGEST_BYTES]; WIDTH] {
            // The zero-padded prefix shares its last word with the public key.
            let prefixes = candidates.map(|rho| {
                let mut bytes = [0; NODE_BYTES.next_multiple_of(8)];
                bytes[..NODE_BYTES].copy_from_slice(rho.as_slice());
                bytes
            });
            let mut state = self.0;
            for (i, word) in state.iter_mut().enumerate().take(NODE_BYTES.div_ceil(8)) {
                *word |= Word::new(core::array::from_fn(|lane| {
                    u64::from_le_bytes(prefixes[lane].as_chunks::<8>().0[i])
                }));
            }
            batch::permute(&mut state);
            core::array::from_fn(|lane| {
                let mut digest = [0; DIGEST_BYTES];
                for (bytes, word) in digest.as_chunks_mut::<8>().0.iter_mut().zip(state.iter()) {
                    *bytes = word.to_array()[lane].to_le_bytes();
                }
                digest
            })
        }
    }
}

pub(crate) struct SecretReader(Shake256Reader);

impl SecretReader {
    pub(crate) fn take<const N: usize>(&mut self) -> [u8; N] {
        let mut bytes = [0; N];
        self.0.read(&mut bytes);
        bytes
    }
}
