//! Single-input latency and independent-message SIMD throughput.

use std::{fmt::Debug, hint::black_box, time::Instant};

const NODE_BYTES: usize = 20;
type Node = alloy_primitives::FixedBytes<NODE_BYTES>;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[path = "support/mod.rs"]
mod baseline;

fn time<T: PartialEq + Debug>(
    name: &str,
    bytes: usize,
    width: usize,
    expected: T,
    mut hash: impl FnMut() -> T,
) {
    assert_eq!(hash(), expected, "{name} for {bytes}-byte input");
    if std::env::var_os("KECCAK_STACK_ONLY").is_some() {
        return;
    }
    let mut samples = [0u128; 7];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..10_000 {
            black_box(hash());
        }
        *sample = start.elapsed().as_nanos() / (10_000 * width) as u128;
    }
    samples.sort();
    println!(
        "{bytes} bytes {name} x{width} min {} median {} max {} ns/message",
        samples[0], samples[3], samples[6]
    );
}

fn node(digest: [u8; 32]) -> Node {
    Node::from_slice(&digest[..NODE_BYTES])
}

fn check<const N: usize>() {
    let message =
        |lane: usize| -> [u8; N] { core::array::from_fn(|i| (i * 37 + 11 + lane * 83) as u8) };
    let input = message(0);
    let digest = alloy_primitives::keccak256_uncached(input).0;
    time("alloy node20", N, 1, node(digest), || {
        node(alloy_primitives::keccak256_uncached(black_box(input)).0)
    });
    time("alloy digest32", N, 1, digest, || {
        alloy_primitives::keccak256_uncached(black_box(input)).0
    });
    time("scalar digest32", N, 1, digest, || {
        lean_keccak::keccak256(black_box(input))
    });
    #[cfg(feature = "asm")]
    time("asm digest32", N, 1, digest, || {
        lean_keccak::keccak256_asm(black_box(input))
    });
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        use lean_keccak::{BATCH_WIDTH, keccak256_batch};
        let inputs = core::array::from_fn(message);
        let digests = inputs.map(|input| alloy_primitives::keccak256_uncached(input).0);
        let nodes = digests.map(node);
        time("existing SIMD node20", N, BATCH_WIDTH, nodes, || {
            baseline::hash(black_box(inputs))
        });
        time("dispatched node20", N, BATCH_WIDTH, nodes, || {
            keccak256_batch(black_box(inputs)).map(node)
        });
        time("dispatched digest32", N, BATCH_WIDTH, digests, || {
            keccak256_batch(black_box(inputs))
        });
    }
}

fn main() {
    #[cfg(feature = "asm")]
    println!("Assembly implementation: {}", sha3_asm::IMPL);
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        let simd = if cfg!(target_feature = "avx2") {
            "AVX2"
        } else {
            "SSE2"
        };
        let selected = if lean_keccak::batch_uses_avx512() {
            "AVX-512VL"
        } else {
            simd
        };
        println!("existing SIMD: {simd}, dispatched: {selected}");
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    println!("SIMD batches unavailable");
    println!("leanSPHINCS inputs");
    check::<62>();
    check::<66>();
    check::<82>();
    check::<112>();
    check::<120>();
    println!("Additional inputs including 144-bit workloads");
    check::<58>();
    check::<76>();
    check::<128>();
    check::<132>();
}
