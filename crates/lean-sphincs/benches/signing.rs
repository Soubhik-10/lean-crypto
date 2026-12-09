//! Compare serial, cached and internally parallel signing on the same fixture.
//! Set SIGNING_SIGNATURES_OUT to export all 16 signatures after the final timed round.

use alloy_primitives::Keccak256;
use lean_sphincs::{
    B256, Signature, SigningKey, ThreadPoolBuilder, key_gen, key_gen_parallel, sign, sign_parallel,
    verify,
};
use std::{hint::black_box, io::Write, time::Instant};

fn measure(name: &str, iterations: usize, mut operation: impl FnMut(usize)) {
    let started = Instant::now();
    for i in 0..iterations {
        operation(i);
    }
    println!(
        "{name},{:.3}",
        started.elapsed().as_secs_f64() * 1e6 / iterations as f64
    );
}

fn main() {
    let threads = std::env::args()
        .skip(1)
        .find(|argument| argument != "--bench")
        .map_or(16, |argument| {
            argument.parse::<usize>().expect("worker count")
        });
    assert!(threads > 0, "worker count must be positive");
    let pool = ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .unwrap();
    pool.broadcast(|_| ());
    let seed = B256::new(std::array::from_fn(|i| (37 * i + 11) as u8));
    let messages: [B256; 16] =
        std::array::from_fn(|k| B256::new(std::array::from_fn(|i| (7 * i + 3 + k) as u8)));
    let warm = SigningKey::new_parallel(&seed, &pool);
    for message in &messages {
        let signature = warm.sign(message).unwrap();
        assert_eq!(warm.sign_parallel(message, &pool).unwrap(), signature);
        assert!(verify(&warm.public_key(), message, signature.as_slice()));
    }
    println!("workers,{threads}");
    println!("operation,microseconds_per_operation");
    for round in 1..=3 {
        println!("round,{round}");
        let mut public_key = B256::ZERO;
        for _ in 0..20 {
            public_key = black_box(key_gen(black_box(&seed)));
        }
        measure("key_gen", 10, |_| {
            public_key = black_box(key_gen(black_box(&seed)))
        });
        let mut signatures = [Signature::ZERO; 16];
        measure("sign", 16, |i| {
            signatures[i] = sign(black_box(&seed), black_box(&messages[i])).unwrap();
        });
        let mut hasher = Keccak256::new();
        for signature in &signatures {
            hasher.update(signature.as_slice());
        }
        let digest = hasher.finalize();
        let expected: B256 = "0x3ec3bf0725a4f588c65854e0bbb1f917c05a823dd6ff06234c229fd564877890"
            .parse()
            .unwrap();
        assert_eq!(digest, expected);
        println!("signature_digest,{digest}");
        let mut valid = true;
        measure("verify", 2000, |i| {
            valid &= black_box(verify(
                black_box(&public_key),
                black_box(&messages[i % 16]),
                black_box(signatures[i % 16].as_slice()),
            ));
        });
        assert!(valid);
        let mut prepared = SigningKey::new(&seed);
        measure("prepare_key", 10, |_| {
            prepared = black_box(SigningKey::new(black_box(&seed)))
        });
        assert_eq!(prepared.public_key(), public_key);
        let mut actual = [Signature::ZERO; 16];
        measure("sign_cached", 16, |i| {
            actual[i] = prepared.sign(black_box(&messages[i])).unwrap();
        });
        assert_eq!(actual, signatures);
        measure("key_gen_parallel", 10, |_| {
            public_key = black_box(key_gen_parallel(black_box(&seed), &pool));
        });
        assert_eq!(public_key, prepared.public_key());
        measure("sign_parallel", 16, |i| {
            actual[i] = sign_parallel(black_box(&seed), black_box(&messages[i]), &pool).unwrap();
        });
        assert_eq!(actual, signatures);
        measure("prepare_key_parallel", 10, |_| {
            prepared = black_box(SigningKey::new_parallel(black_box(&seed), &pool));
        });
        assert_eq!(prepared.public_key(), public_key);
        measure("sign_cached_parallel", 16, |i| {
            actual[i] = prepared
                .sign_parallel(black_box(&messages[i]), &pool)
                .unwrap();
        });
        assert_eq!(actual, signatures);
        println!("checked,all cached and parallel outputs match serial signatures");
        if round == 3
            && let Ok(path) = std::env::var("SIGNING_SIGNATURES_OUT")
        {
            let mut output = std::fs::File::create(path).unwrap();
            for signature in &signatures {
                output.write_all(signature.as_slice()).unwrap();
            }
        }
    }
}
