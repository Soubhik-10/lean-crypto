use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
use divan::{Bencher, black_box};
use lean_crypto::{Signer, Verifier, ml_dsa, slh_dsa};

const MESSAGE: [u8; 32] = [0x11; 32];

fn ml<P: ml_dsa::MlDsaParams>() -> ml_dsa::SigningKey<P> {
    ml_dsa::SigningKey::from_seed(black_box(&[7; 32]))
}

fn slh<P: slh_dsa::SlhDsaParams>() -> impl FnMut() -> slh_dsa::SigningKey<P> {
    let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
    move || slh_dsa::SigningKey::new(&mut rng)
}

// CodSpeed's PR table can omit the module path. Keep the scheme in the leaf.
macro_rules! suite {
    ($name:ident, $source:ident, $generate:expr) => {
        mod $name {
            use super::*;

            #[divan::bench(name = concat!(stringify!($name), "_keypair_from_", stringify!($source)))]
            fn key_gen(bencher: Bencher) {
                bencher.bench_local($generate);
            }

            #[divan::bench(name = concat!(stringify!($name), "_sign"))]
            fn sign(bencher: Bencher) {
                let key = ($generate)();
                bencher.bench(|| key.sign(black_box(&MESSAGE)).unwrap());
            }

            #[divan::bench(name = concat!(stringify!($name), "_verify"))]
            fn verify(bencher: Bencher) {
                let key = ($generate)();
                let public = key.verifying_key();
                let signature = key.sign(&MESSAGE).unwrap();
                let bytes = signature.as_ref();
                assert!(public.verify(&MESSAGE, bytes));
                bencher.bench(|| public.verify(black_box(&MESSAGE), black_box(bytes)));
            }
        }
    };
}

suite!(ml_dsa_44, seed, ml::<ml_dsa::MlDsa44>);
suite!(ml_dsa_65, seed, ml::<ml_dsa::MlDsa65>);
suite!(slh_dsa_shake_128s, rng, slh::<slh_dsa::Shake128s>());
suite!(slh_dsa_shake_256s, rng, slh::<slh_dsa::Shake256s>());
suite!(slh_dsa_shake_256f, rng, slh::<slh_dsa::Shake256f>());

fn main() {
    divan::main();
}
