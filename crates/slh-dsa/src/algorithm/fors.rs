//! Batch FORS leaves during signing and independent paths during verification.

#[cfg(test)]
extern crate std;

use core::array;
#[cfg(test)]
use core::{cell::Cell, hint::black_box};
#[cfg(test)]
use std::{
    time::{Duration, Instant},
    vec,
};

use super::{Address, Hashes};
#[cfg(test)]
use super::{FORS_PRF, FORS_TREE, Params, SHAKE128S, SHAKE256F, SHAKE256S};
use lean_keccak_lanes::WIDTH;
use zeroize::Zeroizing;

#[cfg(test)]
std::thread_local! {
    static BATCHED: Cell<bool> = const { Cell::new(true) };
    static PROFILE: Cell<bool> = const { Cell::new(false) };
    static FORS: Cell<Duration> = const { Cell::new(Duration::ZERO) };
}

#[cfg(test)]
pub(super) fn begin() -> Option<Instant> {
    PROFILE.get().then(Instant::now)
}

#[cfg(test)]
pub(super) fn batched() -> bool {
    BATCHED.get()
}

#[cfg(test)]
pub(super) fn end(start: Option<Instant>) {
    if let Some(start) = start {
        FORS.set(start.elapsed());
    }
}

impl<const N: usize> Hashes<N> {
    // All paths in a group advance at the same height. The tree number
    // remains in the index as each low bit selects the sibling order.
    pub(super) fn fors_roots(
        &self,
        tree: Address,
        indices: &[usize; WIDTH],
        paths: &[u8],
        height: usize,
    ) -> [[u8; N]; WIDTH] {
        let paths = paths.as_chunks::<N>().0;
        let read = |lane: usize, level: usize| paths[lane * (height + 1) + level];
        let mut nodes = array::from_fn(|lane| read(lane, 0));
        self.short_nodes(indices.map(|i| tree.position(0, i)), &mut nodes);
        for level in 1..=height {
            let mut right = array::from_fn(|lane| read(lane, level));
            for lane in 0..WIDTH {
                if indices[lane] >> (level - 1) & 1 != 0 {
                    core::mem::swap(&mut nodes[lane], &mut right[lane]);
                }
            }
            self.short_hashes(
                indices.map(|i| tree.position(level, i >> level)),
                &mut nodes,
                Some(&right),
            );
        }
        nodes
    }
}

pub(super) struct Leaves<'a, const N: usize> {
    hashes: &'a Hashes<N>,
    seed: &'a [u8; N],
    tree: Address,
    prf: Address,
}

impl<'a, const N: usize> Leaves<'a, N> {
    pub(super) fn new(hashes: &'a Hashes<N>, seed: &'a [u8], tree: Address, prf: Address) -> Self {
        Self {
            hashes,
            seed: seed.try_into().unwrap(),
            tree,
            prf,
        }
    }

    fn group(&self, first: usize, leaves: &mut [[u8; N]], target: usize, selected: &mut [u8]) {
        if let Ok(full) = <&mut [[u8; N]; WIDTH]>::try_from(&mut *leaves) {
            let mut values = Zeroizing::new([[0; N]; WIDTH]);
            for value in values.iter_mut() {
                value.copy_from_slice(self.seed);
            }
            self.hashes.short_nodes(
                array::from_fn(|lane| self.prf.position(0, first + lane)),
                &mut values,
            );
            if let Some(value) = target.checked_sub(first).and_then(|lane| values.get(lane)) {
                selected.copy_from_slice(value);
            }
            self.hashes.short_nodes(
                array::from_fn(|lane| self.tree.position(0, first + lane)),
                &mut values,
            );
            full.copy_from_slice(values.as_slice());
        } else {
            for (lane, leaf) in leaves.iter_mut().enumerate() {
                let i = first + lane;
                let value = Zeroizing::new(self.hashes.node(self.prf.position(0, i), self.seed));
                if i == target {
                    selected.copy_from_slice(value.as_slice());
                }
                *leaf = self.hashes.node(self.tree.position(0, i), value.as_slice());
            }
        }
    }

    pub(super) fn build(
        &self,
        height: usize,
        target: usize,
        selected: &mut [u8],
        auth: &mut [u8],
    ) -> [u8; N] {
        let mut cache = [[0; N]; WIDTH];
        let start = (target >> height) << height;
        let end = start + (1 << height);
        self.hashes.build(self.tree, height, target, auth, |i| {
            let lane = (i - start) % WIDTH;
            if lane == 0 {
                let count = (end - i).min(WIDTH);
                self.group(i, &mut cache[..count], target, selected);
            }
            cache[lane]
        })
    }
}

#[cfg(test)]
fn inputs<const N: usize>(params: &Params<N>) -> Zeroizing<[u8; 128]> {
    let mut key = Zeroizing::new([0; 128]);
    let (seed, rest) = key[..4 * N].split_at_mut(N);
    let (prf, public) = rest.split_at_mut(N);
    let (pk_seed, root) = public.split_at_mut(N);
    for (i, byte) in seed.iter_mut().enumerate() {
        *byte = i as u8 ^ 0xda;
    }
    prf.fill(0xd2);
    pk_seed.fill(0x42);
    root.copy_from_slice(&params.public_root(seed, pk_seed));
    key
}

#[cfg(test)]
fn check_tree<const N: usize>(params: &Params<N>) {
    let seed = [0xd1; N];
    let pk_seed = [0x20; N];
    let hashes = Hashes::new(&pk_seed);
    let addr = Address::new(0, u64::MAX);
    let tree = addr.domain(FORS_TREE, 15);
    let prf = addr.domain(FORS_PRF, 15);
    let leaves = Leaves::new(&hashes, &seed, tree, prf);
    let size = 1 << params.fors_height;
    // Include a final overlapping group to compare the last roots even
    // when verification handles the last paths individually.
    let stride = (params.fors_height + 1) * N;
    let paths: std::vec::Vec<u8> = (0..stride * params.fors_trees).map(|i| i as u8).collect();
    let last = params.fors_trees - WIDTH;
    for start in (0..last).step_by(WIDTH).chain([last]) {
        let indices = array::from_fn(|i| {
            let t = start + i;
            t * size + if t % 2 == 0 { 0 } else { size - 1 }
        });
        let group = &paths[start * stride..][..WIDTH * stride];
        let roots = hashes.fors_roots(tree, &indices, group, params.fors_height);
        for ((target, root), part) in indices
            .into_iter()
            .zip(roots)
            .zip(group.chunks_exact(stride))
        {
            let (selected, auth) = part.split_at(N);
            let leaf = hashes.node(tree.position(0, target), selected);
            assert_eq!(root, hashes.climb(tree, target, leaf, auth));
        }
    }

    for tree_index in [0, params.fors_trees / 2, params.fors_trees - 1] {
        let start = tree_index * size;
        for target in [start, start + size - 1] {
            let mut expected = Zeroizing::new([0; N]);
            let mut expected_auth = vec![0; params.fors_height * N];
            let scalar = hashes.build(tree, params.fors_height, target, &mut expected_auth, |i| {
                let value = Zeroizing::new(hashes.node(prf.position(0, i), &seed));
                if i == target {
                    expected.copy_from_slice(value.as_slice());
                }
                hashes.node(tree.position(0, i), value.as_slice())
            });
            let mut selected = Zeroizing::new([0; N]);
            let mut auth = vec![0; expected_auth.len()];
            let batched = leaves.build(
                params.fors_height,
                target,
                selected.as_mut_slice(),
                &mut auth,
            );
            assert_eq!(*expected, *selected);
            assert_eq!(auth, expected_auth);
            assert_eq!(batched, scalar);
            let leaf = hashes.node(tree.position(0, target), selected.as_slice());
            assert_eq!(hashes.climb(tree, target, leaf, &auth), scalar);
        }
        // The real trees contain a power-of-two number of leaves. Exercise each
        // nonempty residual width directly at the last tree-global positions.
        for count in 1..WIDTH {
            let mut cache = [[0; N]; WIDTH];
            let target = start + size - 1;
            let first = target + 1 - count;
            let mut selected = Zeroizing::new([0; N]);
            leaves.group(first, &mut cache[..count], target, selected.as_mut_slice());
            let secret = Zeroizing::new(hashes.node(prf.position(0, target), &seed));
            assert_eq!(*selected, *secret);
            for (lane, leaf) in cache[..count].iter().enumerate() {
                let index = first + lane;
                let secret = Zeroizing::new(hashes.node(prf.position(0, index), &seed));
                assert_eq!(
                    *leaf,
                    hashes.node(tree.position(0, index), secret.as_slice())
                );
            }
        }
    }
}

#[cfg(test)]
fn check_signatures<const N: usize>(params: &Params<N>) {
    let key = inputs(params);
    let mut scalar = vec![0; params.signature_len()];
    let mut batched = vec![0; params.signature_len()];
    let random = [0xbb; N];
    for (msg, ctx) in [
        (b"first".as_slice(), [].as_slice()),
        (b"second".as_slice(), [0xc5; 255].as_slice()),
    ] {
        for entropy in [None, Some(random.as_slice())] {
            BATCHED.set(false);
            assert!(params.sign(&key[..4 * N], msg, ctx, entropy, &mut scalar, None));
            BATCHED.set(true);
            assert!(params.sign(&key[..4 * N], msg, ctx, entropy, &mut batched, None));
            assert_eq!(scalar, batched);
            let pk = &key[2 * N..4 * N];
            assert!(params.verify(pk, msg, ctx, &batched));
            assert!(!params.verify(pk, msg, ctx, &batched[..batched.len() - 1]));
            for offset in [N, 2 * N, N + params.fors_bytes() - 1] {
                batched[offset] ^= 1;
                assert!(!params.verify(pk, msg, ctx, &batched));
                batched[offset] ^= 1;
            }
        }
    }
    BATCHED.set(false);
}

#[test]
fn scalar_agreement() {
    check_tree(&SHAKE128S);
    check_tree(&SHAKE256S);
    check_tree(&SHAKE256F);
    check_signatures(&SHAKE128S);
    check_signatures(&SHAKE256S);
    check_signatures(&SHAKE256F);
}

#[cfg(test)]
fn profile<const N: usize>(name: &str, params: &Params<N>) {
    let key = inputs(params);
    let mut signature = vec![0; params.signature_len()];
    for sample in 0..7u8 {
        let modes = [sample % 2 == 1, sample % 2 == 0];
        let msg = &[sample; 64];
        let mut first = vec![0; signature.len()];
        for (pass, batch) in modes.into_iter().enumerate() {
            BATCHED.set(batch);
            PROFILE.set(true);
            let start = Instant::now();
            assert!(params.sign(
                black_box(&key[..4 * N]),
                black_box(msg),
                b"bench",
                None,
                &mut signature,
                None,
            ));
            let total = start.elapsed();
            let fors = FORS.get();
            PROFILE.set(false);
            if pass == 0 {
                first.copy_from_slice(&signature);
            } else {
                assert_eq!(first, signature);
            }
            let mode = if batch { "batch" } else { "scalar" };
            std::println!(
                "{name},{WIDTH},{sample},{mode},{},{},{}",
                total.as_nanos(),
                fors.as_nanos(),
                (total - fors).as_nanos(),
            );
        }
    }
    BATCHED.set(false);
}

#[test]
#[ignore = "local wall-clock signing benchmark"]
fn signing_profile() {
    std::println!("scheme,lanes,sample,mode,sign_ns,fors_ns,other_ns");
    profile("SHAKE-128s", &SHAKE128S);
    profile("SHAKE-256s", &SHAKE256S);
    profile("SHAKE-256f", &SHAKE256F);
}
