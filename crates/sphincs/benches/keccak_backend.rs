//! End-to-end timings for the selectable Keccak backend.

use lean_sphincs::{B256, v160};
use std::{hint::black_box, time::Instant};

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sse2",
    feature = "fast-keccak"
))]
#[path = "../src/hash/dispatch.rs"]
mod dispatch;

fn main() {
    let backend = if !cfg!(all(target_arch = "x86_64", target_feature = "sse2")) {
        "scalar"
    } else if cfg!(target_feature = "avx2") {
        "AVX2"
    } else {
        "SSE2"
    };
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "sse2",
        feature = "fast-keccak"
    ))]
    let backend = if dispatch::uses_avx512(v160::PUBLIC_KEY_BYTES / 2) {
        "AVX-512VL"
    } else {
        backend
    };
    println!(
        "160-v1 batch backend: {backend}, fast-keccak: {}, asm-keccak: {}",
        cfg!(feature = "fast-keccak"),
        cfg!(feature = "asm-keccak")
    );
    let stack_only = std::env::var_os("KECCAK_STACK_ONLY").is_some();
    let mut samples = [[0u128; 4]; 7];
    for (i, sample) in samples.iter_mut().enumerate() {
        let seed = B256::repeat_byte(0x42 + i as u8);
        let message = v160::Message::repeat_byte(0x23 + i as u8);
        let signer = v160::SigningKey::from_seed(&seed);
        let key = signer.public_key();
        let signature = signer.sign(&message).unwrap();
        assert!(v160::verify(&key, &message, signature.as_slice()));

        let start = Instant::now();
        let generated = black_box(v160::key_gen(black_box(&seed)));
        sample[0] = start.elapsed().as_micros();
        assert_eq!(generated, key);

        let start = Instant::now();
        let signed = black_box(v160::sign(black_box(&seed), black_box(&message)));
        sample[1] = start.elapsed().as_micros();
        assert_eq!(signed.unwrap(), signature);

        let start = Instant::now();
        let cached = black_box(black_box(&signer).sign(black_box(&message)));
        sample[2] = start.elapsed().as_micros();
        assert_eq!(cached.unwrap(), signature);

        let start = Instant::now();
        if stack_only {
            // The fixture check already called verification. Skip repeated timing.
            return;
        }
        for _ in 0..100 {
            black_box(v160::verify(
                black_box(&key),
                black_box(&message),
                black_box(signature.as_slice()),
            ));
        }
        sample[3] = start.elapsed().as_micros() / 100;
    }
    for (i, name) in [
        "key generation",
        "one-shot signing",
        "cached signing",
        "verification",
    ]
    .into_iter()
    .enumerate()
    {
        let mut times = samples.map(|sample| sample[i]);
        times.sort();
        println!(
            "{name} min {} median {} max {} us",
            times[0], times[3], times[6]
        );
    }
}
