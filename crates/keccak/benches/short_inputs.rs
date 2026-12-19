//! Single-input latency and independent-message SIMD throughput.

use std::{hint::black_box, time::Instant};

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
type Node = alloy_primitives::FixedBytes<18>;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[path = "support/mod.rs"]
mod baseline;

fn time(name: &str, bytes: usize, width: usize, mut hash: impl FnMut(usize)) {
    let mut samples = [0u128; 7];
    for sample in &mut samples {
        let start = Instant::now();
        for i in 0..10_000 {
            hash(i);
        }
        *sample = start.elapsed().as_nanos() / (10_000 * width) as u128;
    }
    samples.sort();
    println!(
        "{bytes} bytes {name} min {} median {} max {} ns/message",
        samples[0], samples[3], samples[6]
    );
}

fn check<const N: usize>() {
    let input: [u8; N] = core::array::from_fn(|i| (i * 37 + 11) as u8);
    assert_eq!(
        lean_keccak::keccak256(input),
        alloy_primitives::keccak256_uncached(input).0
    );
    time("alloy", N, 1, |_| {
        black_box(alloy_primitives::keccak256_uncached(black_box(input)));
    });
    time("scalar", N, 1, |_| {
        black_box(lean_keccak::keccak256(black_box(input)));
    });
    #[cfg(feature = "asm")]
    time("asm", N, 1, |_| {
        black_box(lean_keccak::keccak256_asm(black_box(input)));
    });
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    time("existing_simd", N, baseline::WIDTH, |_| {
        black_box(baseline::hash(black_box([input; baseline::WIDTH])));
    });
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    time("simd", N, lean_keccak::BATCH_WIDTH, |_| {
        black_box(lean_keccak::keccak256_batch(black_box(
            [input; lean_keccak::BATCH_WIDTH],
        )));
    });
}

fn main() {
    check::<58>();
    check::<62>();
    check::<66>();
    check::<76>();
    check::<82>();
    check::<112>();
    check::<120>();
    check::<128>();
    check::<132>();
}
