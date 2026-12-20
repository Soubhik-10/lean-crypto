//! Opt-in WOTS+ SIMD experiment. The production backend uses the scalar path.

extern crate std;

use core::{array, hint::black_box};
use std::{
    cell::Cell,
    time::{Duration, Instant},
    vec,
};

use shake::Update;
use zeroize::{Zeroize, Zeroizing};

use super::{Address, Hashes, WOTS_HASH, WOTS_PK, WOTS_PRF, digits, finish};
use crate::algorithm::{Params, SHAKE128S, SHAKE256F, SHAKE256S};

#[path = "../../../keccak/src/batch.rs"]
#[allow(
    dead_code,
    reason = "Reuse the permutation without the Keccak-256 framing"
)]
mod batch;

use batch::WIDTH;
#[cfg(not(target_feature = "avx2"))]
use wide::u64x2 as Word;
#[cfg(target_feature = "avx2")]
use wide::u64x4 as Word;

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Scalar,
    Batch,
    Profile,
}

std::thread_local! {
    static MODE: Cell<Mode> = const { Cell::new(Mode::Scalar) };
    static LEAF_TIME: Cell<Duration> = const { Cell::new(Duration::ZERO) };
}

pub(super) fn mode() -> Mode {
    MODE.get()
}

pub(super) fn start_profile() -> Instant {
    Instant::now()
}

pub(super) fn finish_profile<const N: usize>(start: Option<Instant>, result: [u8; N]) -> [u8; N] {
    if let Some(start) = start {
        LEAF_TIME.set(LEAF_TIME.get() + start.elapsed());
    }
    result
}

// SHAKE256(PK.seed || ADRS || value) fits one 136-byte rate block for both N.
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
        let mut lanes = packed.to_array();
        for (dst, output) in values.iter_mut().zip(lanes.iter()) {
            dst.as_chunks_mut::<8>().0[word] = output.to_le_bytes();
        }
        lanes.zeroize();
    }
    bytemuck::cast_slice_mut::<Word, u64>(&mut state).zeroize();
}

impl<const N: usize> Hashes<N> {
    pub(super) fn wots_leaf_batch(
        &self,
        addr: Address,
        key: usize,
        sk_seed: &[u8],
        mut sign: Option<(&[u8], &mut [u8])>,
    ) -> [u8; N] {
        let prf = addr.domain(WOTS_PRF, key);
        let hash = addr.domain(WOTS_HASH, key);
        let mut ends = self.start(addr.domain(WOTS_PK, key));
        let chains = 2 * N + 3;
        let tail = chains / WIDTH * WIDTH;
        for start in (0..tail).step_by(WIDTH) {
            let mut values = Zeroizing::new([[0u8; N]; WIDTH]);
            for value in values.iter_mut() {
                value.copy_from_slice(sk_seed);
            }
            short_nodes(
                &self.1,
                array::from_fn(|i| prf.position(start + i, 0)),
                &mut values,
            );

            for step in 0..=15 {
                if let Some((lengths, signature)) = &mut sign {
                    for (i, value) in values.iter().enumerate() {
                        let chain = start + i;
                        if step == usize::from(lengths[chain]) {
                            signature[chain * N..][..N].copy_from_slice(value);
                        }
                    }
                }
                if step < 15 {
                    short_nodes(
                        &self.1,
                        array::from_fn(|i| hash.position(start + i, step)),
                        &mut values,
                    );
                }
            }
            for value in values.iter() {
                ends.update(value);
            }
        }

        for i in tail..chains {
            let mut value = self.node(prf.position(i, 0), sk_seed);
            let mut step = 0;
            if let Some((lengths, signature)) = &mut sign {
                step = lengths[i];
                self.walk(hash, i, 0..step, &mut value);
                signature[i * N..][..N].copy_from_slice(&value);
            }
            self.walk(hash, i, step..15, &mut value);
            ends.update(&value);
            value.zeroize();
        }
        finish(ends)
    }
}

fn leaf_agrees<const N: usize>() {
    let sk_seed = [0x2e; N];
    let hashes = Hashes::<N>::new(&[0x56; N]);
    let address = Address::new(0, u64::MAX);
    let msg = [0x0f; N];
    let digits = digits(&msg);
    let mut scalar_signature = vec![0; (2 * N + 3) * N];
    let mut batch_signature = vec![0; scalar_signature.len()];
    let scalar = hashes.wots_leaf(
        address,
        15,
        &sk_seed,
        Some((&digits, &mut scalar_signature)),
    );
    let batched =
        hashes.wots_leaf_batch(address, 15, &sk_seed, Some((&digits, &mut batch_signature)));
    assert_eq!(batched, scalar);
    assert_eq!(batch_signature, scalar_signature);
    assert_eq!(
        hashes.wots_recover(address, 15, &msg, &batch_signature),
        scalar
    );
}

fn raw_key<const N: usize>(params: &Params<N>, mode: Mode) -> Zeroizing<[u8; 128]> {
    let mut key = Zeroizing::new([0u8; 128]);
    let (seed, tail) = key[..4 * N].split_at_mut(N);
    seed.fill(0x41);
    let (prf, public) = tail.split_at_mut(N);
    prf.fill(0x53);
    let (pk_seed, root) = public.split_at_mut(N);
    pk_seed.fill(0x29);
    MODE.set(mode);
    root.copy_from_slice(&params.public_root(seed, pk_seed));
    key
}

fn agreement<const N: usize>(params: &Params<N>) {
    let scalar_key = raw_key(params, Mode::Scalar);
    let batch_key = raw_key(params, Mode::Batch);
    assert_eq!(*scalar_key, *batch_key);

    let mut scalar_signature = vec![0; params.signature_len()];
    let mut batch_signature = vec![0; params.signature_len()];
    let entropy = [0x8a; N];
    for (msg, ctx) in [
        (b"first".as_slice(), [].as_slice()),
        (b"second".as_slice(), [7; 255].as_slice()),
    ] {
        for randomness in [None, Some(entropy.as_slice())] {
            MODE.set(Mode::Scalar);
            assert!(params.sign(
                &scalar_key[..4 * N],
                msg,
                ctx,
                randomness,
                &mut scalar_signature,
                None,
            ));
            MODE.set(Mode::Batch);
            assert!(params.sign(
                &batch_key[..4 * N],
                msg,
                ctx,
                randomness,
                &mut batch_signature,
                None,
            ));
            assert_eq!(batch_signature, scalar_signature);
            assert!(params.verify(&batch_key[2 * N..4 * N], msg, ctx, &batch_signature));
            batch_signature[params.signature_len() - 1] ^= 1;
            assert!(!params.verify(&batch_key[2 * N..4 * N], msg, ctx, &batch_signature));
        }
    }
    MODE.set(Mode::Scalar);
}

#[test]
fn wots_chain_agreement() {
    leaf_agrees::<16>();
    leaf_agrees::<32>();
}

#[test]
fn wots_signing_agreement_128s() {
    agreement(&SHAKE128S);
}

#[test]
fn wots_signing_agreement_256s() {
    agreement(&SHAKE256S);
}

#[test]
fn wots_signing_agreement_256f() {
    agreement(&SHAKE256F);
}

fn elapsed(run: impl FnOnce()) -> Duration {
    let start = Instant::now();
    run();
    start.elapsed()
}

fn measure<const N: usize>(params: &Params<N>, name: &str) {
    const SAMPLES: u8 = 7;
    let key = raw_key(params, Mode::Scalar);
    let mut signature = vec![0; params.signature_len()];
    let mut sign = |mode, i| {
        MODE.set(mode);
        assert!(params.sign(
            &key[..4 * N],
            black_box(&[i; 64]),
            b"wots",
            None,
            black_box(&mut signature),
            None,
        ));
    };

    sign(Mode::Scalar, 0);
    sign(Mode::Batch, 0);
    LEAF_TIME.set(Duration::ZERO);
    let profile_total = elapsed(|| sign(Mode::Profile, 0));
    let profile_wots = LEAF_TIME.get();
    let mut baseline = [Duration::ZERO; SAMPLES as usize];
    let mut batch = baseline;
    let mut scalar_root = baseline;
    let mut batch_root = baseline;
    for i in 0..SAMPLES {
        if i % 2 == 0 {
            baseline[usize::from(i)] = elapsed(|| sign(Mode::Scalar, i));
            batch[usize::from(i)] = elapsed(|| sign(Mode::Batch, i));
        } else {
            batch[usize::from(i)] = elapsed(|| sign(Mode::Batch, i));
            baseline[usize::from(i)] = elapsed(|| sign(Mode::Scalar, i));
        }
        MODE.set(Mode::Scalar);
        scalar_root[usize::from(i)] = elapsed(|| {
            black_box(params.public_root(&key[..N], &key[2 * N..3 * N]));
        });
        MODE.set(Mode::Batch);
        batch_root[usize::from(i)] = elapsed(|| {
            black_box(params.public_root(&key[..N], &key[2 * N..3 * N]));
        });
    }
    MODE.set(Mode::Scalar);
    let stats = |mut values: [Duration; SAMPLES as usize]| {
        values.sort_unstable();
        let ms = |d: Duration| d.as_secs_f64() * 1e3;
        std::format!(
            "{:.3} [{:.3}..{:.3}]",
            ms(values[3]),
            ms(values[0]),
            ms(values[6])
        )
    };
    std::println!(
        "{name} WOTS {:.2}% | sign scalar {} SIMD {} | public root scalar {} SIMD {}",
        profile_wots.as_secs_f64() / profile_total.as_secs_f64() * 100.0,
        stats(baseline),
        stats(batch),
        stats(scalar_root),
        stats(batch_root)
    );
}

#[test]
#[ignore = "release benchmark; run explicitly on an idle machine"]
fn measure_wots_batches() {
    std::println!("WOTS WIDTH {WIDTH}; median [min..max] over 7 observations in milliseconds");
    measure(&SHAKE128S, "SHAKE-128s");
    measure(&SHAKE256S, "SHAKE-256s");
    measure(&SHAKE256F, "SHAKE-256f");
}
