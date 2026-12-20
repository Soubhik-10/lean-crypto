// WOTS+C signing, codeword validation and public-key recovery.

use super::{
    Node,
    hash::{HashContext, SecretReader, truncate},
    params::{CHAIN_END, NODE_BYTES, TARGET_SUM, WOTS_CHAINS},
    signature::Reader,
};
use alloy_primitives::{B256, Keccak256};

// FIPS 205 chain/key domains and leanSPHINCS's WOTS+C encoding domain.
const WOTS_CHAIN: u32 = 0;
const WOTS_PUBLIC_KEY: u32 = 1;
const WOTS_ENCODING: u32 = 7;
const WOTS_PRF: u32 = 5;

pub(crate) fn recover_wots(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    key_pair: u32,
    message: Node,
) -> Option<Node> {
    address.set_domain(WOTS_ENCODING, key_pair);
    let code = address.encode(&message, reader.take()?);
    let digits = codeword(&code)?;

    address.set_domain(WOTS_PUBLIC_KEY, key_pair);
    let mut ends = address.accumulator();
    address.set_domain(WOTS_CHAIN, key_pair);
    recover_chains(address, reader, &digits, &mut ends)?;
    Some(truncate(ends.finalize()))
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
fn recover_chains(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    digits: &[u8; WOTS_CHAINS],
    ends: &mut Keccak256,
) -> Option<()> {
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        let value = Node::new(*reader.take()?);
        let value = walk_chain(address, chain as u32, digits[chain], CHAIN_END, value);
        ends.update(value);
        chain += 1;
    }
    Some(())
}
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn recover_chains(
    address: &mut HashContext,
    reader: &mut Reader<'_>,
    digits: &[u8; WOTS_CHAINS],
    ends: &mut Keccak256,
) -> Option<()> {
    let mut addresses = core::array::from_fn(|_| address.clone());
    let nodes = read_window(reader)?;
    let nodes = recover_window(address, &mut addresses, digits, nodes);
    super::hash::append_nodes(ends, &nodes);
    Some(())
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn read_window(reader: &mut Reader<'_>) -> Option<[Node; WOTS_CHAINS]> {
    let mut nodes = [Node::ZERO; WOTS_CHAINS];
    let mut lane = 0;
    while lane < WOTS_CHAINS {
        nodes[lane] = Node::new(*reader.take()?);
        lane += 1;
    }
    Some(nodes)
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn recover_window(
    address: &mut HashContext,
    addresses: &mut [HashContext; super::hash::VERIFY_BATCH_WIDTH],
    digits: &[u8; WOTS_CHAINS],
    mut nodes: [Node; WOTS_CHAINS],
) -> [Node; WOTS_CHAINS] {
    use super::hash::VERIFY_BATCH_WIDTH;
    let mut chains = [0; VERIFY_BATCH_WIDTH];
    let mut steps = [0; VERIFY_BATCH_WIDTH];
    let mut can_carry = false;
    let mut count = 0;
    let mut step = 0;
    while step < CHAIN_END {
        let mut chain = 0;
        while chain < WOTS_CHAINS {
            if digits[chain] <= step {
                chains[count] = chain;
                steps[count] = step;
                count += 1;
                if count == VERIFY_BATCH_WIDTH {
                    recover_group(addresses, &mut nodes, chains, steps);
                    count = 0;
                    can_carry = true;
                }
            }
            chain += 1;
        }
        // Active chains stay active. Once a step fills a group, its queued suffix
        // is disjoint from the next step's prefix that completes that group.
        if !can_carry || step + 1 == CHAIN_END {
            let mut tail = 0;
            while tail < count {
                let chain = chains[tail];
                address.set_position(chain as u32, u32::from(steps[tail]));
                nodes[chain] = address.hash_node(&nodes[chain].0);
                tail += 1;
            }
            count = 0;
        }
        step += 1;
    }
    nodes
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn recover_group(
    addresses: &mut [HashContext; super::hash::VERIFY_BATCH_WIDTH],
    nodes: &mut [Node; WOTS_CHAINS],
    chains: [usize; super::hash::VERIFY_BATCH_WIDTH],
    steps: [u8; super::hash::VERIFY_BATCH_WIDTH],
) {
    let mut lane = 0;
    while lane < super::hash::VERIFY_BATCH_WIDTH {
        addresses[lane].set_position(chains[lane] as u32, u32::from(steps[lane]));
        lane += 1;
    }
    let values = core::array::from_fn(|lane| nodes[chains[lane]]);
    let next = HashContext::hash_nodes(addresses, values);
    let mut lane = 0;
    while lane < super::hash::VERIFY_BATCH_WIDTH {
        nodes[chains[lane]] = next[lane];
        lane += 1;
    }
}

fn codeword(code: &Node) -> Option<[u8; WOTS_CHAINS]> {
    let digits = core::array::from_fn(|i| (code[i / 2] >> (4 - 4 * (i % 2))) & 15);
    let mut sum = 0u16;
    let mut i = 0;
    while i < WOTS_CHAINS {
        sum += u16::from(digits[i]);
        i += 1;
    }
    if sum == TARGET_SUM {
        Some(digits)
    } else {
        None
    }
}

fn walk_chain(address: &mut HashContext, chain: u32, start: u8, end: u8, mut node: Node) -> Node {
    let mut step = start;
    while step < end {
        address.set_position(chain, u32::from(step));
        node = address.hash_node(&node.0);
        step += 1;
    }
    node
}

fn find_encoding(
    address: &mut HashContext,
    message: &Node,
    counter_limit: u64,
) -> Option<(u32, [u8; WOTS_CHAINS])> {
    let mut counter = 0u64;
    #[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
    if NODE_BYTES == 20 {
        use super::hash::VERIFY_BATCH_WIDTH as WIDTH;

        while counter_limit - counter >= WIDTH as u64 {
            let codes = address.encode_batch(message, counter as u32);
            for code in codes {
                if let Some(digits) = codeword(&code) {
                    return Some((counter as u32, digits));
                }
                counter += 1;
            }
        }
    }
    while counter < counter_limit {
        if let Some(digits) = codeword(&address.encode(message, &(counter as u32).to_be_bytes())) {
            return Some((counter as u32, digits));
        }
        counter += 1;
    }
    None
}

fn chain_secrets(address: &mut HashContext, seed: &B256, key_pair: u32) -> SecretReader {
    address.set_domain(WOTS_PRF, key_pair);
    address.set_position(0, 0);
    let secrets = address.secrets(seed);
    address.set_domain(WOTS_CHAIN, key_pair);
    secrets
}

pub(crate) fn public_leaf(address: &mut HashContext, seed: &B256, key_pair: u32) -> Node {
    address.set_domain(WOTS_PUBLIC_KEY, key_pair);
    let mut ends = address.accumulator();
    let mut secrets = chain_secrets(address, seed, key_pair);
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use super::hash::VERIFY_BATCH_WIDTH as WIDTH;
        const { assert!(WOTS_CHAINS.is_multiple_of(WIDTH)) };
        let mut addresses = core::array::from_fn(|_| address.clone());
        let mut chain = 0;
        while chain < WOTS_CHAINS {
            let mut values = [Node::ZERO; WIDTH];
            let mut lane = 0;
            while lane < WIDTH {
                values[lane] = Node::new(secrets.take());
                lane += 1;
            }
            // Only the four-lane AVX2 backend benefits from reusing packed inputs.
            #[cfg(all(
                feature = "v160",
                target_feature = "avx2",
                not(feature = "fast-keccak")
            ))]
            if NODE_BYTES == 20 {
                let nodes = address.chain_ends(chain, values);
                super::hash::append_nodes(&mut ends, &nodes);
                chain += WIDTH;
                continue;
            }
            let mut step = 0;
            while step < CHAIN_END {
                let mut lane = 0;
                while lane < WIDTH {
                    addresses[lane].set_position((chain + lane) as u32, u32::from(step));
                    lane += 1;
                }
                values = HashContext::hash_nodes(&mut addresses, values);
                step += 1;
            }
            super::hash::append_nodes(&mut ends, &values);
            chain += WIDTH;
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    {
        let mut chain = 0;
        while chain < WOTS_CHAINS {
            let node = Node::new(secrets.take());
            let node = walk_chain(address, chain as u32, 0, CHAIN_END, node);
            ends.update(node);
            chain += 1;
        }
    }
    truncate(ends.finalize())
}

#[cfg(all(
    test,
    feature = "v160",
    not(feature = "fast-keccak"),
    target_arch = "x86_64",
    target_feature = "avx2"
))]
#[test]
fn batched_chain_endpoints_match_scalar_walks() {
    use super::hash::VERIFY_BATCH_WIDTH as WIDTH;
    let mut address = HashContext::new(&super::PublicKey::repeat_byte(0x55));
    address.set_tree(1, 0x1234);
    let mut secrets = chain_secrets(&mut address, &B256::repeat_byte(0x42), 19);
    for first in (0..WOTS_CHAINS).step_by(WIDTH) {
        let starts = core::array::from_fn(|_| Node::new(secrets.take()));
        let ends = address.chain_ends(first, starts);
        for lane in 0..WIDTH {
            let expected = walk_chain(
                &mut address,
                (first + lane) as u32,
                0,
                CHAIN_END,
                starts[lane],
            );
            assert_eq!(ends[lane], expected);
        }
    }
}

pub(crate) fn sign(
    address: &mut HashContext,
    seed: &B256,
    key_pair: u32,
    message: &Node,
    output: &mut [u8],
    counter_limit: u64,
) -> Option<()> {
    address.set_domain(WOTS_ENCODING, key_pair);
    // The least admissible counter is required for deterministic signing.
    let (counter, digits) = find_encoding(address, message, counter_limit)?;
    output[..4].copy_from_slice(&counter.to_be_bytes());
    let mut secrets = chain_secrets(address, seed, key_pair);
    let mut chain = 0;
    while chain < WOTS_CHAINS {
        let node = Node::new(secrets.take());
        let node = walk_chain(address, chain as u32, 0, digits[chain], node);
        output[4 + chain * NODE_BYTES..4 + (chain + 1) * NODE_BYTES]
            .copy_from_slice(node.as_slice());
        chain += 1;
    }
    Some(())
}

#[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
#[test]
fn encoding_batches_preserve_counter_order_and_budget() {
    use super::hash::VERIFY_BATCH_WIDTH as WIDTH;

    let mut address = HashContext::new(&super::PublicKey::repeat_byte(0x21));
    address.set_domain(WOTS_ENCODING, 7);
    let message = Node::repeat_byte(0x7c);
    let last = u32::MAX - (WIDTH as u32 - 1);
    assert_eq!(
        address.encode_batch(&message, last),
        core::array::from_fn(|i| address.encode(&message, &(last + i as u32).to_be_bytes()))
    );
    let expected = (0..100_000u32)
        .find_map(|i| {
            codeword(&address.encode(&message, &i.to_be_bytes())).map(|digits| (i, digits))
        })
        .unwrap();
    let n = u64::from(expected.0);
    let width = WIDTH as u64;
    for limit in [0, width - 1, width, width + 1, n, n + 1, n + width] {
        assert_eq!(
            find_encoding(&mut address, &message, limit),
            (limit > n).then_some(expected)
        );
    }
}
