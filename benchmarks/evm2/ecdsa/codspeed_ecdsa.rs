use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
use divan::{Bencher, black_box};
use p384_reference as rustcrypto_p384;
use p521_reference as rustcrypto_p521;
use signature::{RandomizedSigner, Verifier};

#[derive(Clone, Copy, Debug)]
enum Backend {
    Native,
    RustCrypto,
}

const BACKENDS: [Backend; 2] = [Backend::Native, Backend::RustCrypto];
const MESSAGE: &[u8] = b"ECDSA operation benchmark";

fn rng() -> ChaCha20Rng {
    ChaCha20Rng::from_seed([0x42; 32])
}

macro_rules! suite {
    ($curve:ident, $reference:ident) => {
        mod $curve {
            use super::$reference::{ecdsa as reference, elliptic_curve::Generate};
            use super::*;
            use lean_ecdsa::$curve as native;

            fn keys() -> (native::SigningKey, reference::SigningKey) {
                let mut secret = [0; native::SECRET_KEY_BYTES];
                secret[native::SECRET_KEY_BYTES - 1] = 7;
                let key = native::SigningKey::from_slice(&secret).unwrap();
                let other = reference::SigningKey::from_slice(&secret).unwrap();
                assert_eq!(
                    key.verifying_key().to_sec1_point(false).as_bytes(),
                    other.verifying_key().to_sec1_point(false).as_bytes()
                );
                (key, other)
            }

            #[divan::bench(name = concat!(stringify!($curve), "_keypair_from_rng"), args = BACKENDS)]
            fn key_gen(bencher: Bencher, backend: Backend) {
                let mut rng = rng();
                match backend {
                    Backend::Native => bencher.bench_local(|| native::key_gen(&mut rng)),
                    Backend::RustCrypto => {
                        bencher.bench_local(|| reference::SigningKey::generate_from_rng(&mut rng))
                    }
                }
            }

            #[divan::bench(name = concat!(stringify!($curve), "_sign"), args = BACKENDS)]
            fn sign(bencher: Bencher, backend: Backend) {
                let (key, other) = keys();
                let mut rng = rng();
                match backend {
                    Backend::Native => bencher
                        .bench_local(|| native::sign(&key, black_box(MESSAGE), &mut rng).unwrap()),
                    Backend::RustCrypto => bencher.bench_local(|| -> reference::Signature {
                        other
                            .try_sign_with_rng(&mut rng, black_box(MESSAGE))
                            .unwrap()
                    }),
                }
            }

            #[divan::bench(name = concat!(stringify!($curve), "_sign_prehash"))]
            fn sign_prehash(bencher: Bencher) {
                let key = keys().0;
                let digest = [0x42; native::DIGEST_BYTES];
                let mut rng = rng();
                let signature = native::sign_prehash(&key, &digest, &mut rng).unwrap();
                assert!(native::verify_prehash(
                    key.verifying_key().to_sec1_point(false).as_bytes(),
                    &digest,
                    &signature.to_bytes(),
                ));
                bencher.bench_local(|| native::sign_prehash(black_box(&key), black_box(&digest), &mut rng).unwrap());
            }

            #[divan::bench(name = concat!(stringify!($curve), "_verify"), args = BACKENDS)]
            fn verify(bencher: Bencher, backend: Backend) {
                let (key, other) = keys();
                let public = key.verifying_key().to_sec1_point(false);
                let sig = native::sign(&key, MESSAGE, &mut rng()).unwrap().to_bytes();
                let expected: reference::Signature =
                    other.try_sign_with_rng(&mut rng(), MESSAGE).unwrap();
                assert_eq!(sig.as_slice(), expected.to_bytes().as_slice());
                assert!(native::verify(public.as_bytes(), MESSAGE, &sig));
                other.verifying_key().verify(MESSAGE, &expected).unwrap();

                // Include uncompressed SEC1 and raw signature parsing on both paths.
                match backend {
                    Backend::Native => bencher.bench(|| {
                        native::verify(
                            black_box(public.as_bytes()),
                            black_box(MESSAGE),
                            black_box(&sig),
                        )
                    }),
                    Backend::RustCrypto => bencher.bench(|| {
                        let key =
                            reference::VerifyingKey::from_sec1_bytes(black_box(public.as_bytes()))
                                .unwrap();
                        let sig = reference::Signature::from_slice(black_box(&sig)).unwrap();
                        key.verify(black_box(MESSAGE), &sig).is_ok()
                    }),
                }
            }

            #[divan::bench(name = concat!(stringify!($curve), "_verify_prepared"), args = BACKENDS)]
            fn verify_prepared(bencher: Bencher, backend: Backend) {
                let (key, other) = keys();
                let sig = native::sign(&key, MESSAGE, &mut rng()).unwrap();
                let reference_sig = reference::Signature::from_slice(&sig.to_bytes()).unwrap();
                assert!(key.verifying_key().verify(MESSAGE, &sig).is_ok());
                other.verifying_key().verify(MESSAGE, &reference_sig).unwrap();
                match backend {
                    Backend::Native => bencher.bench(|| key.verifying_key().verify(black_box(MESSAGE), black_box(&sig))),
                    Backend::RustCrypto => bencher.bench(|| other.verifying_key().verify(black_box(MESSAGE), black_box(&reference_sig))),
                }
            }

            #[divan::bench(name = concat!(stringify!($curve), "_parse_compressed"), args = BACKENDS)]
            fn parse_compressed(bencher: Bencher, backend: Backend) {
                let public = keys().0.verifying_key().to_sec1_point(true);
                match backend {
                    Backend::Native => bencher.bench(|| {
                        native::VerifyingKey::from_sec1_bytes(black_box(public.as_bytes())).unwrap()
                    }),
                    Backend::RustCrypto => bencher.bench(|| {
                        reference::VerifyingKey::from_sec1_bytes(black_box(public.as_bytes()))
                            .unwrap()
                    }),
                }
            }
        }
    };
}

suite!(p384, rustcrypto_p384);
suite!(p521, rustcrypto_p521);

fn main() {
    divan::main();
}
