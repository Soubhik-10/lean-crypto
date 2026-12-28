//! Time public verification phases on the same uncompressed SEC1 input.
//! Run alongside fixed_moduli_timings for isolated field arithmetic.
#![cfg(all(test, feature = "p384", feature = "p521"))]

extern crate std;

use crate::{api, arithmetic::Uint, point::Curve};
use core::hint::black_box;
use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use std::{println, time::Instant};

fn measure<T>(label: &str, mut operation: impl FnMut() -> T) {
    black_box(operation());
    let mut times = [0; 7];
    for time in &mut times {
        let start = Instant::now();
        for _ in 0..64 {
            black_box(operation());
        }
        *time = start.elapsed().as_nanos() / 64;
    }
    times.sort_unstable();
    println!(
        "{label} median {} ns [{}..{}]",
        times[3], times[0], times[6]
    );
}

fn phases<const N: usize>(curve: &Curve<N>, pk: &[u8], digest: &[u8], signature: &[u8]) {
    let (point, _, _) = api::decode_point(curve, pk).unwrap();
    let r = Uint::from_be_bytes(&signature[..curve.bytes]);
    let s = Uint::from_be_bytes(&signature[curve.bytes..]);
    assert!(api::verify_digest(curve, &point, digest, r, s));

    // The fixture digest fits both orders. Use the same two public scalars
    // as verify_digest and check the projective result before timing.
    let order = &curve.order;
    let e = Uint::from_be_bytes(digest);
    assert!(bool::from(e.ct_lt(&order.modulus)));
    let s_mont = order.to_mont(s);
    let inverse = order.invert(s_mont);
    let u = order.from_mont(order.mul(order.to_mont(e), inverse));
    let v = order.from_mont(order.mul(order.to_mont(r), inverse));
    let generator = curve.generator();
    let multiply =
        || generator.mul_add_public(black_box(u), black_box(&point), black_box(v), curve);
    assert!(multiply().has_signature_x(r, curve));
    measure("order inversion", || order.invert(black_box(s_mont)));
    measure("public double-scalar multiplication", multiply);
    measure("prepared verify_digest", || {
        api::verify_digest(curve, black_box(&point), black_box(digest), r, s)
    });
}

#[test]
#[ignore = "release benchmark"]
fn verification_phases() {
    macro_rules! profile {
        ($curve:ident) => {{
            use crate::$curve as curve;
            let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
            let key = curve::key_gen(&mut rng);
            let pk = key.verifying_key().to_sec1_point(false);
            let digest = [0x5a; curve::DIGEST_BYTES];
            let signature = curve::sign_prehash(&key, &digest, &mut rng)
                .unwrap()
                .to_bytes();
            let verify = || {
                curve::verify_prehash(
                    black_box(pk.as_bytes()),
                    black_box(&digest),
                    black_box(&signature),
                )
            };
            assert!(verify());
            println!("{}", stringify!($curve));
            phases(&curve::CURVE, pk.as_bytes(), &digest, &signature);
            measure("encoded verify_prehash", verify);
        }};
    }
    profile!(p384);
    profile!(p521);
}
