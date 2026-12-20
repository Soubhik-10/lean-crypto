//! Compare the native implementation with the independent RustCrypto reference.

use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use signature::{RandomizedSigner, Verifier};
use std::{hint::black_box, time::Instant};

fn batch<T>(operation: &mut impl FnMut() -> T) -> u128 {
    let start = Instant::now();
    for _ in 0..32 {
        black_box(operation());
    }
    start.elapsed().as_nanos() / 32
}

fn compare<T, U>(
    curve: &str,
    operation: &str,
    mut wrapped: impl FnMut() -> T,
    mut reference: impl FnMut() -> U,
) {
    let mut samples = [[0u128; 2]; 7];
    for (sample, times) in samples.iter_mut().enumerate() {
        if sample % 2 == 0 {
            times[0] = batch(&mut wrapped);
            times[1] = batch(&mut reference);
        } else {
            times[1] = batch(&mut reference);
            times[0] = batch(&mut wrapped);
        }
    }
    for (index, backend) in ["lean-ecdsa", "RustCrypto"].into_iter().enumerate() {
        let mut times = samples.map(|times| times[index]);
        times.sort();
        println!("{curve} {operation} {backend} median {} ns", times[3]);
    }
}

macro_rules! measure {
    ($curve:ident, $backend:ident) => {{
        use lean_ecdsa::$curve as curve;
        use $backend::{
            ecdsa::{Signature, SigningKey, VerifyingKey},
            elliptic_curve::Generate,
        };
        let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
        let mut reference_rng = rng.clone();
        let mut secret = [0; curve::SECRET_KEY_BYTES];
        secret[curve::SECRET_KEY_BYTES - 1] = 7;
        let key = curve::SigningKey::from_slice(&secret).unwrap();
        let reference_key = SigningKey::from_slice(&secret).unwrap();
        let public_key = curve::VerifyingKey::from(&key).to_sec1_point(false);
        assert_eq!(
            public_key.as_bytes(),
            reference_key
                .verifying_key()
                .to_sec1_point(false)
                .as_bytes()
        );
        let compressed = key.verifying_key().to_sec1_point(true);
        let message = b"ECDSA operation benchmark";
        let signature = curve::sign(&key, message, &mut rng).unwrap().to_bytes();
        let reference_signature: Signature = reference_key
            .try_sign_with_rng(&mut reference_rng, message)
            .unwrap();
        assert!(curve::verify(public_key.as_bytes(), message, &signature));
        assert!(curve::verify(
            public_key.as_bytes(),
            message,
            &reference_signature.to_bytes(),
        ));
        reference_key
            .verifying_key()
            .verify(message, &Signature::from_slice(&signature).unwrap())
            .unwrap();
        compare(
            stringify!($curve),
            "key generation",
            || curve::key_gen(&mut rng),
            || SigningKey::generate_from_rng(&mut reference_rng),
        );
        compare(
            stringify!($curve),
            "signing",
            || curve::sign(&key, black_box(message), &mut rng).unwrap(),
            || {
                let signed: Signature = reference_key
                    .try_sign_with_rng(&mut reference_rng, black_box(message))
                    .unwrap();
                signed
            },
        );
        compare(
            stringify!($curve),
            "verification",
            || {
                assert!(curve::verify(
                    black_box(public_key.as_bytes()),
                    black_box(message),
                    black_box(&signature)
                ));
            },
            || {
                let parsed_key =
                    VerifyingKey::from_sec1_bytes(black_box(public_key.as_bytes())).unwrap();
                let parsed_signature = Signature::from_slice(black_box(&signature)).unwrap();
                assert!(
                    parsed_key
                        .verify(black_box(message), &parsed_signature)
                        .is_ok()
                );
            },
        );
        compare(
            stringify!($curve),
            "compressed key parsing",
            || curve::VerifyingKey::from_sec1_bytes(black_box(compressed.as_bytes())).unwrap(),
            || VerifyingKey::from_sec1_bytes(black_box(compressed.as_bytes())).unwrap(),
        );
    }};
}

fn main() {
    measure!(p384, p384_reference);
    measure!(p521, p521_reference);
}
