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

fn top_tree<P: slh_dsa::SlhDsaParams>(_: &slh_dsa::SigningKey<P>) -> Vec<u8> {
    vec![0; slh_dsa::SigningKey::<P>::TOP_TREE_CACHE_LEN]
}

fn bench_into(
    bencher: Bencher,
    public: &impl Verifier<Message = [u8]>,
    expected: &[u8],
    sign: impl Fn(&[u8], &mut [u8]),
) {
    let mut output = vec![0; expected.len()];
    sign(&MESSAGE, &mut output);
    assert_eq!(output, expected);
    assert!(public.verify(&MESSAGE, &output));
    bencher.bench_local(|| {
        sign(black_box(&MESSAGE), &mut output);
        black_box(&output);
    });
}

// CodSpeed's PR table can omit the module path. Keep the scheme in the leaf.
macro_rules! suite {
    ($name:ident, $source:ident, $generate:expr $(, $cache:ident)?) => {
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

            #[divan::bench(name = concat!(stringify!($name), "_sign_into"))]
            fn sign_into(bencher: Bencher) {
                let key = ($generate)();
                let owned = key.sign(&MESSAGE).unwrap();
                bench_into(bencher, &key.verifying_key(), owned.as_ref(), |msg, out| {
                    key.sign_with_context_into(msg, &[], out).unwrap();
                });
            }

            $(
                #[divan::bench(name = concat!(stringify!($name), "_prepare_top_tree"))]
                fn prepare_top_tree(bencher: Bencher) {
                    let key = ($generate)();
                    let mut nodes = $cache(&key);
                    bencher.bench_local(|| {
                        black_box(key.prepare(black_box(&mut nodes)).unwrap());
                    });
                }

                #[divan::bench(name = concat!(stringify!($name), "_sign_cached"))]
                fn sign_cached(bencher: Bencher) {
                    let key = ($generate)();
                    let mut nodes = $cache(&key);
                    let cached = key.prepare(&mut nodes).unwrap();
                    let signature = cached.sign_with_context(&MESSAGE, &[]).unwrap();
                    assert_eq!(signature.as_ref(), key.sign(&MESSAGE).unwrap().as_ref());
                    assert!(key.verifying_key().verify(&MESSAGE, signature.as_ref()));
                    bencher.bench(|| cached.sign_with_context(black_box(&MESSAGE), &[]).unwrap());
                }

                #[divan::bench(name = concat!(stringify!($name), "_sign_cached_message_bytes"), args = [32, 1024])]
                fn sign_cached_message(bencher: Bencher, length: usize) {
                    let key = ($generate)();
                    let mut nodes = $cache(&key);
                    let cached = key.prepare(&mut nodes).unwrap();
                    let message = vec![0x42; length];
                    let expected = key.sign(&message).unwrap();
                    let actual = cached.sign_with_context(&message, &[]).unwrap();
                    assert_eq!(expected.as_ref(), actual.as_ref());
                    assert!(key.verifying_key().verify(&message, actual.as_ref()));
                    let mut output = vec![0; expected.as_ref().len()];
                    bencher.bench_local(|| {
                        cached.sign_with_context_into(black_box(&message), &[], &mut output).unwrap();
                        black_box(&output);
                    });
                }

                #[divan::bench(name = concat!(stringify!($name), "_sign_cached_into"))]
                fn sign_cached_into(bencher: Bencher) {
                    let key = ($generate)();
                    let mut nodes = $cache(&key);
                    let cached = key.prepare(&mut nodes).unwrap();
                    let owned = key.sign(&MESSAGE).unwrap();
                    bench_into(bencher, &key.verifying_key(), owned.as_ref(), |msg, out| {
                        cached.sign_with_context_into(msg, &[], out).unwrap();
                    });
                }
            )?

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
suite!(
    slh_dsa_shake_128s,
    rng,
    slh::<slh_dsa::Shake128s>(),
    top_tree
);
suite!(
    slh_dsa_shake_256s,
    rng,
    slh::<slh_dsa::Shake256s>(),
    top_tree
);
suite!(
    slh_dsa_shake_256f,
    rng,
    slh::<slh_dsa::Shake256f>(),
    top_tree
);

fn main() {
    divan::main();
}
