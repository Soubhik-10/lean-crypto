//! Indexed parallel execution of deterministic signing tasks.

use crate::{
    B256, SignError, Signature, SigningKey,
    hash::HashContext,
    params::{
        FORS_BYTES, FORS_OPENING_BYTES, FORS_TREES, LAYER_HEIGHTS, MAX_TREE_HEIGHT, NODE_BYTES,
        WOTS_BYTES, WOTS_CHAINS,
    },
    signing::{COUNTER_LIMIT, expand_key},
    signing_tasks::{self as tasks, LOWER_SUBTREES, SUBTREE_HEIGHT, TOP_LEAVES},
};
use alloy_primitives::B128;
use rayon::prelude::*;

pub use rayon::{ThreadPool, ThreadPoolBuilder};

const LEAVES_PER_TASK: usize = 8;
const _: () = assert!(LAYER_HEIGHTS[0] == 8 && LAYER_HEIGHTS[1] == 8);

/// Derives a public key using `pool` to build its top tree.
///
/// Construct and reuse the pool outside timed or latency-sensitive operations.
pub fn key_gen_parallel(secret_seed: &B256, pool: &ThreadPool) -> B256 {
    SigningKey::new_parallel(secret_seed, pool).public_key()
}

/// Signs one message digest using `pool` within the signing operation.
///
/// The output and errors are identical to [`crate::sign`]. The same signing
/// domain and per-seed message budget apply. Reuse a [`SigningKey`] to avoid
/// rebuilding the public top tree for every message.
///
/// # Errors
///
/// Returns [`SignError::CounterExhausted`] if a layer exhausts its counters.
pub fn sign_parallel(
    secret_seed: &B256,
    message: &B256,
    pool: &ThreadPool,
) -> Result<Signature, SignError> {
    SigningKey::new_parallel(secret_seed, pool).sign_parallel(message, pool)
}

impl<'a> SigningKey<'a> {
    /// Prepares a reusable public top tree using `pool` to build its leaves.
    pub fn new_parallel(secret_seed: &'a B256, pool: &ThreadPool) -> Self {
        pool.install(|| {
            let (pk_seed, _) = expand_key(secret_seed);
            let mut public_key = B256::ZERO;
            public_key[..NODE_BYTES].copy_from_slice(pk_seed.as_slice());
            let mut leaves = [B128::ZERO; TOP_LEAVES];
            leaves
                .par_chunks_mut(LEAVES_PER_TASK)
                .enumerate()
                .for_each(|(chunk_index, chunk)| {
                    for (offset, leaf) in chunk.iter_mut().enumerate() {
                        *leaf = tasks::top_leaf(
                            &public_key,
                            secret_seed,
                            (chunk_index * LEAVES_PER_TASK + offset) as u32,
                        );
                    }
                });
            Self::from_top(secret_seed, tasks::top_from_leaves(&public_key, leaves))
        })
    }

    /// Signs one message digest using the prepared top tree and `pool`.
    ///
    /// Trees and bounded counter-search chunks run in parallel, while roots,
    /// openings and counters retain their canonical order. The output and errors
    /// are identical to [`Self::sign`]. The per-seed signing budget still applies.
    ///
    /// # Errors
    ///
    /// Returns [`SignError::CounterExhausted`] if a layer exhausts its counters.
    pub fn sign_parallel(&self, message: &B256, pool: &ThreadPool) -> Result<Signature, SignError> {
        self.sign_parallel_with_limit(message, COUNTER_LIMIT, pool)
    }

    pub(crate) fn sign_parallel_with_limit(
        &self,
        message: &B256,
        counter_limit: u64,
        pool: &ThreadPool,
    ) -> Result<Signature, SignError> {
        pool.install(|| sign_prepared(self, message, counter_limit))
    }
}

fn xmss_tree(
    public_key: &B256,
    seed: &B256,
    layer: u32,
    tree: u64,
    target: u32,
) -> (B128, [B128; MAX_TREE_HEIGHT]) {
    let mut subtrees = [(B128::ZERO, [B128::ZERO; MAX_TREE_HEIGHT]); LOWER_SUBTREES];
    subtrees
        .par_iter_mut()
        .enumerate()
        .for_each(|(index, subtree)| {
            *subtree = tasks::xmss_subtree(public_key, seed, layer, tree, index as u32, target);
        });
    let roots = subtrees.map(|subtree| subtree.0);
    let path = subtrees[(target >> SUBTREE_HEIGHT) as usize].1;
    tasks::xmss_finish(public_key, layer, tree, roots, target, path)
}

fn fors_forest(
    public_key: &B256,
    seed: &B256,
    tree: u64,
    key_pair: u32,
    digest: &[u8; 34],
) -> (B128, [u8; FORS_BYTES]) {
    let mut trees = [(B128::ZERO, [0; FORS_OPENING_BYTES]); FORS_TREES];
    trees
        .par_iter_mut()
        .enumerate()
        .for_each(|(index, opening)| {
            *opening = tasks::fors_tree(public_key, seed, tree, key_pair, digest, index);
        });
    tasks::fors_finish(public_key, tree, key_pair, trees)
}

fn find_encoding(
    address: &HashContext,
    message: &B128,
    counter_limit: u64,
) -> Option<(u32, [u8; WOTS_CHAINS])> {
    let workers = rayon::current_num_threads();
    let mut start = 0;
    while start < counter_limit {
        let (end, _) = tasks::counter_window(start, counter_limit, workers);
        // Claims advance contiguously. Join every claimed chunk before using the
        // least result, including chunks still running below a later winner.
        let search = std::sync::Mutex::new((start, (end, [0; WOTS_CHAINS])));
        (0..workers).into_par_iter().for_each(|_| {
            loop {
                let (first, last) = {
                    let mut state = search.lock().unwrap();
                    if state.0 >= state.1.0 {
                        break;
                    }
                    let range = tasks::counter_chunk(state.0, end, 0);
                    state.0 = range.1;
                    range
                };
                if let Some(found) =
                    tasks::find_encoding_range(&mut address.clone(), message, first, last)
                {
                    let mut state = search.lock().unwrap();
                    if found.0 < state.1.0 {
                        state.1 = found;
                    }
                    break;
                }
            }
        });
        let (counter, digits) = search.into_inner().unwrap().1;
        if counter < end {
            return Some((counter as u32, digits));
        }
        start = end;
    }
    None
}

fn sign_prepared(
    key: &SigningKey<'_>,
    message: &B256,
    counter_limit: u64,
) -> Result<Signature, SignError> {
    let tasks::SigningPlan {
        rho,
        digest,
        layers,
    } = tasks::plan(key.seed, message, &key.public_key);
    let (lower, fors) = rayon::join(
        || {
            rayon::join(
                || xmss_tree(&key.public_key, key.seed, 0, layers[0].0, layers[0].1),
                || xmss_tree(&key.public_key, key.seed, 1, layers[1].0, layers[1].1),
            )
        },
        || fors_forest(&key.public_key, key.seed, layers[0].0, layers[0].1, &digest),
    );
    let messages = [fors.0, lower.0.0, lower.1.0];
    let paths = [lower.0.1, lower.1.1, key.top.path(layers[2].1)];
    let mut signatures = [(false, [0; WOTS_BYTES]); 3];
    signatures
        .par_iter_mut()
        .enumerate()
        .for_each(|(layer, (signed, output))| {
            let mut address = HashContext::new(&key.public_key);
            address.set_tree(layer as u32, layers[layer].0);
            address.set_domain(7, layers[layer].1);
            if let Some((counter, digits)) =
                find_encoding(&address, &messages[layer], counter_limit)
            {
                tasks::wots_chains(
                    &mut address,
                    key.seed,
                    layers[layer].1,
                    &digits,
                    counter,
                    output,
                );
                *signed = true;
            }
        });
    tasks::finish_signature(&rho, &fors.1, &signatures, &paths)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_parallel_search_and_signing_match_serial_results() {
        let public_key = B256::ZERO;
        let mut address = HashContext::new(&public_key);
        address.set_tree(0, 0);
        address.set_domain(7, 0);
        let message = B128::ZERO;
        let expected = tasks::find_encoding_range(&mut address.clone(), &message, 0, 1 << 20)
            .expect("fixed message has an admissible counter");
        let seed = B256::repeat_byte(19);
        let key = SigningKey::new(&seed);
        for workers in [1, 2, 4, 16] {
            let pool = ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap();
            for limit in [
                0,
                1,
                63,
                64,
                65,
                16383,
                16384,
                16385,
                expected.0,
                expected.0 + 1,
                1 << 32,
            ] {
                let actual = pool.install(|| find_encoding(&address, &message, limit));
                let serial = tasks::find_encoding_range(&mut address.clone(), &message, 0, limit)
                    .map(|(counter, digits)| (counter as u32, digits));
                assert_eq!(actual, serial, "workers={workers}, limit={limit}");
            }
            for limit in [0, 1, 1 << 32] {
                assert_eq!(
                    key.sign_parallel_with_limit(&B256::ZERO, limit, &pool),
                    key.sign_with_limit(&B256::ZERO, limit),
                    "workers={workers}, limit={limit}",
                );
            }
        }
        for (start, end) in [
            (u32::MAX as u64 - 1, (1u64 << 32) + 2),
            (u64::MAX - 2, u64::MAX),
        ] {
            let actual = tasks::find_encoding_range(&mut address.clone(), &message, start, end);
            let expected = (start..end).find_map(|counter| {
                crate::wots::codeword(
                    &address
                        .clone()
                        .encode(&message, &(counter as u32).to_be_bytes()),
                )
                .map(|digits| (counter, digits))
            });
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn parallel_signing_preserves_each_first_exhausted_layer() {
        let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
        let key = SigningKey::new(&seed);
        let pools = [1, 4, 16].map(|workers| {
            ThreadPoolBuilder::new()
                .num_threads(workers)
                .build()
                .unwrap()
        });
        let mut covered = [false; 3];
        for message_index in 0..16 {
            let message = B256::new(core::array::from_fn(|i| (7 * i + 3 + message_index) as u8));
            let signature = key.sign(&message).unwrap();
            let counters: [u64; 3] = [4240, 5396, 6552].map(|offset| {
                u64::from(u32::from_be_bytes(
                    signature[offset..offset + 4].try_into().unwrap(),
                ))
            });
            for layer in 0..3 {
                if covered[layer]
                    || counters[..layer]
                        .iter()
                        .any(|&counter| counter >= counters[layer])
                {
                    continue;
                }
                let limit = counters[layer];
                let expected = Err(SignError::CounterExhausted { layer: layer as u8 });
                assert_eq!(key.sign_with_limit(&message, limit), expected);
                for pool in &pools {
                    assert_eq!(
                        key.sign_parallel_with_limit(&message, limit, pool),
                        expected
                    );
                }
                covered[layer] = true;
            }
            if covered.into_iter().all(|layer| layer) {
                break;
            }
        }
        assert_eq!(covered, [true; 3]);
    }
}
