//! Opt-in 160-v1 probe. Build and run with v160-dispatch.py.
use lean_sphincs::{B256, Signature, SigningKey, key_gen, sign, verify};
use std::hint::black_box;

#[path = "../../crates/sphincs/tests/common/mod.rs"]
mod common;
#[path = "../../crates/sphincs/src/hash/dispatch.rs"]
mod dispatch;

include!(env!("STACK_PROBE"));

fn measure<T: PartialEq>(name: &str, expected: T, call: impl Fn() -> T) {
    assert!(call() == expected, "preflight failed for {name}");
    #[cfg(signing_peaks)]
    let value = stack::peak(|| black_box(call()) == expected);
    #[cfg(not(signing_peaks))]
    let value = {
        let start = std::time::Instant::now();
        let actual = black_box(call());
        let ns = start.elapsed().as_nanos();
        assert!(actual == expected);
        ns
    };
    println!("{name},{value}");
}

fn main() {
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let (pk, msg, bytes) = common::known_answer();
    let signature = Signature::from_slice(&bytes);
    let key = SigningKey::from_seed(&seed);
    assert_eq!(key.public_key(), pk);

    // fast-keccak uses four logical lanes, including when they split into SSE2 pairs.
    let short = if dispatch::uses_avx512(20) {
        "AVX-512VL"
    } else {
        "SSE2-pairs"
    };
    println!("{},{short},SSE2,{}", env!("READER"), size_of_val(&key));
    measure("key_gen", pk, || key_gen(black_box(&seed)));
    measure("sign", Ok(signature), || {
        sign(black_box(&seed), black_box(&msg))
    });
    measure("cached", Ok(signature), || {
        black_box(&key).sign(black_box(&msg))
    });
    measure("verify", true, || {
        verify(black_box(&pk), black_box(&msg), black_box(&bytes))
    });
}

#[cfg(any(not(target_feature = "sse2"), target_feature = "avx2"))]
compile_error!("this probe requires the SSE2 baseline for both builds");
