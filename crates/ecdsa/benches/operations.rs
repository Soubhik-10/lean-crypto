//! Compare the native implementation with the independent RustCrypto reference.

use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use sha2::Digest;
use signature::{
    RandomizedSigner, Verifier,
    hazmat::{PrehashVerifier, RandomizedPrehashSigner},
};
use std::{hint::black_box, time::Instant};

fn batch<T>(messages: usize, operation: &mut impl FnMut() -> T) -> u128 {
    let repeats = 32usize.div_ceil(messages);
    let start = Instant::now();
    for _ in 0..repeats {
        black_box(operation());
    }
    start.elapsed().as_nanos() / (repeats * messages) as u128
}

fn sample_pair<T, U>(
    messages: usize,
    mut first: impl FnMut() -> T,
    mut second: impl FnMut() -> U,
) -> [[u128; 7]; 2] {
    let mut samples = [[0u128; 2]; 7];
    for (sample, times) in samples.iter_mut().enumerate() {
        if sample % 2 == 0 {
            times[0] = batch(messages, &mut first);
            times[1] = batch(messages, &mut second);
        } else {
            times[1] = batch(messages, &mut second);
            times[0] = batch(messages, &mut first);
        }
    }
    std::array::from_fn(|index| {
        let mut times = samples.map(|times| times[index]);
        times.sort();
        times
    })
}

fn compare<T, U>(
    curve: &str,
    operation: &str,
    native: impl FnMut() -> T,
    reference: impl FnMut() -> U,
) {
    let samples = sample_pair(1, native, reference);
    for (backend, times) in ["lean-ecdsa", "RustCrypto"].into_iter().zip(samples) {
        println!(
            "{curve} {operation} {backend} median {} ns ({}..{})",
            times[3], times[0], times[6]
        );
    }
}

macro_rules! measure {
    ($curve:ident, $backend:ident, $hash:ty) => {{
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
        compare(
            stringify!($curve),
            "uncompressed key parsing",
            || curve::VerifyingKey::from_sec1_bytes(black_box(public_key.as_bytes())).unwrap(),
            || VerifyingKey::from_sec1_bytes(black_box(public_key.as_bytes())).unwrap(),
        );
        let digest = <$hash>::digest(message);
        compare(
            stringify!($curve),
            "prehash signing",
            || {
                key.sign_prehash_with_rng(&mut rng, black_box(&digest))
                    .unwrap()
            },
            || {
                let signed: Signature = reference_key
                    .sign_prehash_with_rng(&mut reference_rng, black_box(&digest))
                    .unwrap();
                signed
            },
        );
        let long_message = [0xa5; 4096];
        let long_signature = curve::sign(&key, &long_message, &mut rng)
            .unwrap()
            .to_bytes();
        compare(
            stringify!($curve),
            "4096-byte signing",
            || curve::sign(&key, black_box(&long_message), &mut rng).unwrap(),
            || {
                let signed: Signature = reference_key
                    .try_sign_with_rng(&mut reference_rng, black_box(&long_message))
                    .unwrap();
                signed
            },
        );
        compare(
            stringify!($curve),
            "4096-byte verification",
            || {
                assert!(curve::verify(
                    black_box(public_key.as_bytes()),
                    black_box(&long_message),
                    black_box(&long_signature)
                ))
            },
            || {
                reference_key
                    .verifying_key()
                    .verify(
                        black_box(&long_message),
                        &Signature::from_slice(black_box(&long_signature)).unwrap(),
                    )
                    .unwrap()
            },
        );
        let native = curve::Signature::from_slice(&signature).unwrap();
        let reference = Signature::from_slice(&signature).unwrap();
        compare(
            stringify!($curve),
            "prepared prehash verification",
            || {
                key.verifying_key()
                    .verify_prehash(black_box(&digest), &native)
                    .unwrap()
            },
            || {
                reference_key
                    .verifying_key()
                    .verify_prehash(black_box(&digest), &reference)
                    .unwrap()
            },
        );

        // Both paths start with wire bytes and still parse each signature.
        let cases: Vec<_> = (0..256u32)
            .map(|i| {
                let msg = i.to_be_bytes();
                let sig = curve::sign(&key, &msg, &mut rng).unwrap();
                let bytes = sig.to_bytes();
                reference_key
                    .verifying_key()
                    .verify(&msg, &Signature::from_slice(&bytes).unwrap())
                    .unwrap();
                assert!(curve::verify(public_key.as_bytes(), &msg, &bytes));
                key.verifying_key().verify(&msg, &sig).unwrap();
                (msg, bytes)
            })
            .collect();
        let curve = stringify!($curve);
        println!(
            "{curve} prepared key {} bytes",
            size_of::<curve::VerifyingKey>()
        );
        for count in [1, 8, 64, 256] {
            let inputs = &cases[..count];
            let [raw, reuse] = sample_pair(
                count,
                || {
                    for (msg, sig) in black_box(inputs) {
                        assert!(curve::verify(black_box(public_key.as_bytes()), msg, sig));
                    }
                },
                || {
                    let vk = curve::VerifyingKey::from_sec1_bytes(black_box(public_key.as_bytes()))
                        .unwrap();
                    for (msg, sig) in black_box(inputs) {
                        vk.verify(msg, &curve::Signature::from_slice(sig).unwrap())
                            .unwrap();
                    }
                },
            );
            for (mode, times) in [("raw", raw), ("reuse", reuse)] {
                println!(
                    "{curve} {count} messages/key {mode} median {} ns/message ({}..{})",
                    times[3], times[0], times[6]
                );
            }
        }
    }};
}

fn main() {
    measure!(p384, p384_reference, sha2::Sha384);
    measure!(p521, p521_reference, sha2::Sha512);
}
