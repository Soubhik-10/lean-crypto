//! Compile this as an optimized library to inspect the signing call sites.

#![cfg_attr(not(signing_timings), no_std)]

use lean_crypto::{Signer, ml_dsa, slh_dsa};
use ml_dsa::{MlDsa44, MlDsa65};
use slh_dsa::{Shake128s, Shake256f, Shake256s};

macro_rules! probe {
    ($direct:ident, $facade:ident, $into:ident, $family:ident, $params:ty) => {
        #[unsafe(no_mangle)]
        #[inline(never)]
        pub fn $direct(
            key: &$family::SigningKey<$params>,
            message: &[u8],
            output: &mut [u8],
        ) -> bool {
            let Ok(signature) = key.sign_with_context(message, &[]) else {
                return false;
            };
            output.copy_from_slice(signature.as_ref());
            true
        }

        #[unsafe(no_mangle)]
        #[inline(never)]
        pub fn $facade(
            key: &$family::SigningKey<$params>,
            message: &[u8],
            output: &mut [u8],
        ) -> bool {
            let Ok(signature) = Signer::sign(key, message) else {
                return false;
            };
            output.copy_from_slice(signature.as_ref());
            true
        }

        #[unsafe(no_mangle)]
        #[inline(never)]
        pub fn $into(
            key: &$family::SigningKey<$params>,
            message: &[u8],
            output: &mut [u8],
        ) -> bool {
            key.sign_with_context_into(message, &[], output).is_ok()
        }
    };
}

probe!(ml44_direct, ml44_facade, ml44_into, ml_dsa, MlDsa44);
probe!(ml65_direct, ml65_facade, ml65_into, ml_dsa, MlDsa65);
probe!(
    slh128s_direct,
    slh128s_facade,
    slh128s_into,
    slh_dsa,
    Shake128s
);
probe!(
    slh256s_direct,
    slh256s_facade,
    slh256s_into,
    slh_dsa,
    Shake256s
);
probe!(
    slh256f_direct,
    slh256f_facade,
    slh256f_into,
    slh_dsa,
    Shake256f
);

#[cfg(signing_timings)]
fn main() {
    use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
    use std::{hint::black_box, time::Instant};

    fn measure<K>(
        name: &str,
        key: &K,
        signature_len: usize,
        batch: usize,
        methods: [fn(&K, &[u8], &mut [u8]) -> bool; 3],
    ) {
        let mut output = vec![0; signature_len];
        let mut samples = [[0u128; 7]; 3];
        for sample in 0..7 {
            for offset in 0..methods.len() {
                let mode = (sample + offset) % methods.len();
                let start = Instant::now();
                for iteration in 0..batch {
                    let mut message = [0x42; 32];
                    message[0] = sample as u8;
                    message[1] = iteration as u8;
                    assert!(methods[mode](
                        key,
                        black_box(&message),
                        black_box(&mut output)
                    ));
                    black_box(&output);
                }
                samples[mode][sample] = start.elapsed().as_nanos() / batch as u128;
            }
        }
        for (mode, times) in ["direct", "facade", "buffer"].into_iter().zip(&mut samples) {
            times.sort_unstable();
            println!(
                "{name} {mode}: {} ns [{}, {}]",
                times[3], times[0], times[6]
            );
        }
    }

    measure(
        "ML-DSA-44",
        &ml_dsa::SigningKey::from_seed(&[7; 32]),
        2420,
        64,
        [ml44_direct, ml44_facade, ml44_into],
    );
    measure(
        "ML-DSA-65",
        &ml_dsa::SigningKey::from_seed(&[7; 32]),
        3309,
        64,
        [ml65_direct, ml65_facade, ml65_into],
    );
    let mut rng = ChaCha20Rng::from_seed([7; 32]);
    measure(
        "SHAKE-128s",
        &slh_dsa::SigningKey::new(&mut rng),
        7856,
        1,
        [slh128s_direct, slh128s_facade, slh128s_into],
    );
    measure(
        "SHAKE-256s",
        &slh_dsa::SigningKey::new(&mut rng),
        29792,
        1,
        [slh256s_direct, slh256s_facade, slh256s_into],
    );
    measure(
        "SHAKE-256f",
        &slh_dsa::SigningKey::new(&mut rng),
        49856,
        1,
        [slh256f_direct, slh256f_facade, slh256f_into],
    );
}
