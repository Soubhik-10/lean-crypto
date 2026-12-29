//! Differential tests and paired timings for WOTS+ chain batching.

extern crate std;

use core::hint::black_box;
use std::{
    cell::Cell,
    time::{Duration, Instant},
    vec,
};

use lean_keccak_lanes::WIDTH;
use zeroize::Zeroizing;

use super::{Address, Hashes, digits};
use crate::algorithm::{Params, SHAKE128S, SHAKE256F, SHAKE256S};

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Scalar,
    Batch,
    Profile,
}

std::thread_local! {
    static MODE: Cell<Mode> = const { Cell::new(Mode::Batch) };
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

fn leaf_agrees<const N: usize>() {
    let sk_seed = [0x2e; N];
    let hashes = Hashes::<N>::new(&[0x56; N]);
    let address = Address::new(0, u64::MAX);
    let mut msg = [0x0f; N];
    msg[0] = 0x0e; // Nine active chains, one retiring after a single step.
    let digits = digits(&msg);
    let mut scalar_signature = vec![0; (2 * N + 3) * N];
    let mut batch_signature = vec![0; scalar_signature.len()];
    MODE.set(Mode::Scalar);
    let scalar = hashes.wots_leaf(
        address,
        15,
        &sk_seed,
        Some((&digits, &mut scalar_signature)),
    );
    MODE.set(Mode::Batch);
    let batched = hashes.wots_leaf(address, 15, &sk_seed, Some((&digits, &mut batch_signature)));
    assert_eq!(batched, scalar);
    assert_eq!(batch_signature, scalar_signature);
    hashes.wots_sign(address, 15, &sk_seed, &digits, &mut batch_signature);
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
        "{name} batched WOTS {:.2}% | sign scalar {} SIMD {} | public root scalar {} SIMD {}",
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
