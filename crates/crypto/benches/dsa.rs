//! Timings for the enabled pure-mode signature adapters.

use std::{hint::black_box, time::Instant};

fn median(batch: usize, mut run: impl FnMut()) -> u128 {
    let mut samples = [0; 7];
    for time in &mut samples {
        let start = Instant::now();
        for _ in 0..batch {
            run();
        }
        *time = start.elapsed().as_nanos() / batch as u128;
    }
    samples.sort_unstable();
    samples[3]
}

fn measure<S: lean_crypto::Signer<Message = [u8]>>(mut generate: impl FnMut() -> S, batch: usize) {
    use lean_crypto::Verifier;

    let key = generate();
    let public = key.verifying_key();
    let mut message = [0x11; 32];
    let signature = key.sign(&message).unwrap();
    let keygen = median(batch, || {
        black_box(generate());
    });
    let sign = median(batch, || {
        message[0] = message[0].wrapping_add(1);
        black_box(key.sign(black_box(&message)).unwrap());
    });
    let verify = median(batch, || {
        assert!(public.verify(black_box(&[0x11; 32]), signature.as_ref()));
    });
    println!(
        "{:?} keygen {keygen} ns, sign {sign} ns, verify {verify} ns",
        key.scheme()
    );
}

fn main() {
    use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
    use lean_crypto::{
        ml_dsa::{MlDsa44, MlDsa65, SigningKey},
        slh_dsa::{self, Shake128s, Shake256f, Shake256s},
    };
    measure(|| SigningKey::<MlDsa44>::from_seed(black_box(&[7; 32])), 32);
    measure(|| SigningKey::<MlDsa65>::from_seed(black_box(&[7; 32])), 32);
    let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
    measure(|| slh_dsa::SigningKey::<Shake256s>::new(&mut rng), 1);
    measure(|| slh_dsa::SigningKey::<Shake256f>::new(&mut rng), 1);
    measure(|| slh_dsa::SigningKey::<Shake128s>::new(&mut rng), 1);
}
