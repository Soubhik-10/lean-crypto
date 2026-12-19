//! Key generation, signing and verification timings for both ECDSA curves.

use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use std::{hint::black_box, time::Instant};

macro_rules! measure {
    ($curve:ident) => {{
        use lean_ecdsa::$curve as curve;
        let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
        let key = curve::key_gen(&mut rng);
        let public_key = curve::VerifyingKey::from(&key).to_encoded_point(false);
        let message = b"ECDSA operation benchmark";
        let signature = curve::sign(&key, message, &mut rng).unwrap().to_bytes();
        assert!(curve::verify(public_key.as_bytes(), message, &signature));
        let mut samples = [[0u128; 7]; 3];
        for sample in 0..7 {
            let start = Instant::now();
            for _ in 0..32 {
                black_box(curve::key_gen(&mut rng));
            }
            samples[0][sample] = start.elapsed().as_nanos() / 32;
            let start = Instant::now();
            for _ in 0..32 {
                black_box(curve::sign(&key, black_box(message), &mut rng).unwrap());
            }
            samples[1][sample] = start.elapsed().as_nanos() / 32;
            let start = Instant::now();
            for _ in 0..32 {
                assert!(curve::verify(
                    public_key.as_bytes(),
                    black_box(message),
                    &signature
                ));
            }
            samples[2][sample] = start.elapsed().as_nanos() / 32;
        }
        for (name, mut times) in ["key generation", "signing", "verification"]
            .into_iter()
            .zip(samples)
        {
            times.sort();
            println!("{} {} median {} ns", stringify!($curve), name, times[3]);
        }
    }};
}

fn main() {
    measure!(p384);
    measure!(p521);
}
