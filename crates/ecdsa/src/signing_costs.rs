//! Release timings for the two signing paths on deterministic test fixtures.
#![cfg(all(test, feature = "p384", feature = "p521"))]

extern crate std;

#[cfg(feature = "native-sha2")]
use crate::sha2::{Sha384, Sha512};
use crate::{api, arithmetic::Uint};
use core::hint::black_box;
use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use rfc6979::bigint::{U384, U576};
#[cfg(not(feature = "native-sha2"))]
use sha2::{Sha384, Sha512};
use std::{println, time::Instant};
use zeroize::Zeroizing;

fn measure<T>(label: &str, iterations: u32, mut operation: impl FnMut() -> T) {
    black_box(operation());
    let mut times = [0; 7];
    for time in &mut times {
        let start = Instant::now();
        for _ in 0..iterations {
            black_box(operation());
        }
        *time = start.elapsed().as_nanos() / u128::from(iterations);
    }
    times.sort_unstable();
    println!(
        "{label} median {} ns [{}..{}]",
        times[3], times[0], times[6]
    );
}

#[test]
#[ignore = "release benchmark"]
fn signing_phases() {
    macro_rules! profile {
        ($curve:ident, $hash:ty, $uint:ty, $bytes:literal) => {{
            use crate::$curve as curve;
            let curve = &curve::CURVE;
            let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
            let key = curve::key_gen(&mut rng);
            let public = key.verifying_key().to_sec1_point(false);
            let digest = [0x5a; curve::DIGEST_BYTES];
            let signature = curve::sign_prehash(&key, &digest, &mut rng).unwrap();
            assert!(curve::verify_prehash(
                public.as_bytes(),
                &digest,
                signature.as_ref()
            ));

            // Benchmark the first RFC 6979 candidate on public test data.
            // Key serialization and entropy acquisition are outside this row.
            let mut bytes = [0; $bytes];
            curve.order.modulus.write_be_bytes(&mut bytes);
            let order = <$uint>::from_be_slice(&bytes);
            let private = Zeroizing::new(key.to_bytes());
            let entropy = [0x37; curve::SECRET_KEY_BYTES];
            let nonce = || {
                let mut generator = rfc6979::KGenerator::<$hash, _>::new(
                    black_box(private.as_ref()),
                    black_box(&digest),
                    black_box(&entropy),
                    &order,
                );
                let mut output = Zeroizing::new([0; curve::SECRET_KEY_BYTES]);
                generator.fill_next_k(output.as_mut());
                api::Secret(Uint::from_be_bytes(output.as_ref()))
            };
            let scalar = nonce();
            assert!(api::valid_scalar(&scalar.0, curve));
            let point = curve.mul_generator(scalar.0);
            let mont = curve.order.to_mont(scalar.0);
            println!("{}", stringify!($curve));
            measure("nonce generation", 512, nonce);
            measure("generator multiplication", 64, || {
                curve.mul_generator(black_box(scalar.0))
            });
            measure("affine x", 128, || {
                black_box(&point).affine_x(curve).unwrap()
            });
            measure("order inversion", 128, || {
                curve.order.invert(black_box(mont))
            });
            measure("sign prehash", 64, || {
                curve::sign_prehash(black_box(&key), black_box(&digest), &mut rng).unwrap()
            });
        }};
    }
    profile!(p384, Sha384, U384, 48);
    profile!(p521, Sha512, U576, 72);
}
