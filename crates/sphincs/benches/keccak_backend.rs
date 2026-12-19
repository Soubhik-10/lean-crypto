//! End-to-end timings for the selectable Keccak backend.

use lean_sphincs::{B256, v160};
use std::{hint::black_box, time::Instant};

fn main() {
    let seed = B256::repeat_byte(0x42);
    let message = v160::Message::repeat_byte(0x23);
    let signer = v160::SigningKey::from_seed(&seed);
    let key = signer.public_key();
    let signature = signer.sign(&message).unwrap();
    assert!(v160::verify(&key, &message, signature.as_slice()));
    let mut samples = [[0u128; 4]; 7];
    for sample in &mut samples {
        let start = Instant::now();
        assert_eq!(v160::key_gen(black_box(&seed)), key);
        sample[0] = start.elapsed().as_micros();
        let start = Instant::now();
        assert_eq!(v160::sign(black_box(&seed), &message).unwrap(), signature);
        sample[1] = start.elapsed().as_micros();
        let start = Instant::now();
        assert_eq!(black_box(&signer).sign(&message).unwrap(), signature);
        sample[2] = start.elapsed().as_micros();
        let start = Instant::now();
        for _ in 0..100 {
            assert!(v160::verify(
                black_box(&key),
                &message,
                signature.as_slice()
            ));
        }
        sample[3] = start.elapsed().as_micros() / 100;
    }
    println!("fast-keccak {}", cfg!(feature = "fast-keccak"));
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
