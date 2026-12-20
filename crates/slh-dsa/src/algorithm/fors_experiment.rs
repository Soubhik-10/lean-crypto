//! Test-only FORS batching and stage timing.

extern crate std;

use core::{array, cell::Cell, hint::black_box};
use std::{
    time::{Duration, Instant},
    vec,
};

use super::{Address, FORS_PRF, FORS_TREE, Hashes, Params, SHAKE128S, SHAKE256F, SHAKE256S};
use zeroize::{Zeroize, Zeroizing};

#[path = "../../../keccak/src/batch.rs"]
#[allow(dead_code, reason = "Reuse the permutation with SHAKE256 framing")]
mod batch;

use batch::WIDTH;
#[cfg(not(target_feature = "avx2"))]
use wide::u64x2 as Word;
#[cfg(target_feature = "avx2")]
use wide::u64x4 as Word;

std::thread_local! {
    static BATCHED: Cell<bool> = const { Cell::new(false) };
    static PROFILE: Cell<bool> = const { Cell::new(false) };
    static FORS: Cell<Duration> = const { Cell::new(Duration::ZERO) };
}

pub(super) fn batched() -> bool {
    BATCHED.get()
}

pub(super) fn begin() -> Option<Instant> {
    PROFILE.get().then(Instant::now)
}

pub(super) fn end(start: Option<Instant>) {
    if let Some(start) = start {
        FORS.set(start.elapsed());
    }
}

// PK.seed || ADRS || value occupies 64 or 96 bytes, followed by SHAKE padding.
fn short_nodes<const N: usize>(
    pk_seed: &[u8; N],
    addresses: [Address; WIDTH],
    values: &mut [[u8; N]; WIDTH],
) {
    const { assert!(N == 16 || N == 32) };
    let mut state = [Word::new([0; WIDTH]); 25];
    let addresses = addresses.map(Address::to_bytes);
    let words = N / 8;
    for (slot, bytes) in state.iter_mut().zip(pk_seed.as_chunks::<8>().0) {
        *slot = Word::new([u64::from_le_bytes(*bytes); WIDTH]);
    }
    for i in 0..4 {
        state[words + i] = Word::new(array::from_fn(|lane| {
            u64::from_le_bytes(addresses[lane].as_chunks::<8>().0[i])
        }));
    }
    for i in 0..words {
        state[words + 4 + i] = Word::new(array::from_fn(|lane| {
            u64::from_le_bytes(values[lane].as_chunks::<8>().0[i])
        }));
    }
    state[2 * words + 4] = Word::new([0x1f; WIDTH]);
    state[16] = Word::new([1 << 63; WIDTH]);
    batch::permute(&mut state);
    for (word, packed) in state[..words].iter().enumerate() {
        let lanes = Zeroizing::new(packed.to_array());
        for (value, lane) in values.iter_mut().zip(lanes.iter()) {
            value.as_chunks_mut::<8>().0[word] = lane.to_le_bytes();
        }
    }
    bytemuck::cast_slice_mut::<Word, u64>(&mut state).zeroize();
}

pub(super) struct Leaves<'a, const N: usize> {
    hashes: &'a Hashes<N>,
    seed: &'a [u8; N],
    pk_seed: &'a [u8; N],
    tree: Address,
    prf: Address,
}

impl<'a, const N: usize> Leaves<'a, N> {
    pub(super) fn new(
        hashes: &'a Hashes<N>,
        seed: &'a [u8],
        pk_seed: &'a [u8],
        tree: Address,
        prf: Address,
    ) -> Self {
        Self {
            hashes,
            seed: seed.try_into().unwrap(),
            pk_seed: pk_seed.try_into().unwrap(),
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
            short_nodes(
                self.pk_seed,
                array::from_fn(|lane| self.prf.position(0, first + lane)),
                &mut values,
            );
            if let Some(value) = target.checked_sub(first).and_then(|lane| values.get(lane)) {
                selected.copy_from_slice(value);
            }
            short_nodes(
                self.pk_seed,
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

fn check_tree<const N: usize>(params: &Params<N>) {
    let seed = [0xd1; N];
    let pk_seed = [0x20; N];
    let hashes = Hashes::new(&pk_seed);
    let addr = Address::new(0, u64::MAX);
    let tree = addr.domain(FORS_TREE, 15);
    let prf = addr.domain(FORS_PRF, 15);
    let leaves = Leaves::new(&hashes, &seed, &pk_seed, tree, prf);
    let size = 1 << params.fors_height;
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
            assert!(params.verify(&key[2 * N..4 * N], msg, ctx, &batched));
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

fn profile<const N: usize>(name: &str, params: &Params<N>) {
    let key = inputs(params);
    let mut signature = vec![0; params.signature_len()];
    // Interleave all cases, reversing the order on the middle sample.
    for (sample, modes) in [[false, true], [true, false], [false, true]]
        .into_iter()
        .enumerate()
    {
        let messages = [
            b"first".as_slice(),
            b"second".as_slice(),
            b"third".as_slice(),
        ];
        let msg = messages[sample];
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
