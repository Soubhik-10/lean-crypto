//! Checked output-buffer parity and error behavior.

#![cfg(any(feature = "ml-dsa", feature = "slh-dsa"))]

use chacha20::{
    ChaCha20Rng,
    rand_core::{SeedableRng, TryCryptoRng, TryRng},
};

#[derive(Default)]
struct FailingRng(usize);

impl TryRng for FailingRng {
    type Error = std::io::Error;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        unreachable!()
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        unreachable!()
    }

    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> Result<(), Self::Error> {
        self.0 += 1;
        bytes[0] = 0x5a;
        Err(std::io::Error::other("test RNG failure"))
    }
}

impl TryCryptoRng for FailingRng {}

macro_rules! signing_buffers {
    ($test:ident, $key:expr, $len:expr) => {
        #[test]
        fn $test() {
            let key = $key;
            assert!(format!("{key:?}") == "SigningKey { .. }");
            let message = b"output-buffer parity";
            let context = [0x21; 255];
            let mut output = vec![0x42; $len + 1];
            let mut failing_rng = FailingRng::default();

            assert!(
                key.sign_with_context_into(message, &context, &mut output)
                    .is_err()
            );
            assert!(
                key.sign_with_context_into(message, &context, &mut output[..$len - 1])
                    .is_err()
            );
            assert!(
                key.sign_randomized_into(message, &context, &mut failing_rng, &mut output)
                    .is_err()
            );
            assert!(
                key.sign_randomized_into(message, &[0; 256], &mut failing_rng, &mut output[..$len])
                    .is_err()
            );
            assert!(key.sign_with_context(message, &[0; 256]).is_err());
            assert!(
                key.sign_with_context_into(message, &[0; 256], &mut output[..$len])
                    .is_err()
            );
            assert!(
                key.sign_randomized(message, &[0; 256], &mut failing_rng)
                    .is_err()
            );
            assert_eq!(failing_rng.0, 0);
            assert!(
                key.sign_randomized_into(message, &context, &mut failing_rng, &mut output[..$len])
                    .is_err()
            );
            assert_eq!(failing_rng.0, 1);
            assert!(
                key.sign_randomized(message, &context, &mut failing_rng)
                    .is_err()
            );
            assert_eq!(failing_rng.0, 2);
            assert!(output.iter().all(|&byte| byte == 0x42));

            let owned = key.sign_with_context(message, &context).unwrap();
            key.sign_with_context_into(message, &context, &mut output[..$len])
                .unwrap();
            assert_eq!(&output[..$len], AsRef::<[u8]>::as_ref(&owned));

            let mut owned_rng = ChaCha20Rng::from_seed([0x33; 32]);
            let mut buffer_rng = ChaCha20Rng::from_seed([0x33; 32]);
            let owned = key
                .sign_randomized(message, &context, &mut owned_rng)
                .unwrap();
            // Under this fixed nonzero entropy, signing must not silently use deterministic mode.
            assert!(&output[..$len] != AsRef::<[u8]>::as_ref(&owned));
            key.sign_randomized_into(message, &context, &mut buffer_rng, &mut output[..$len])
                .unwrap();
            assert_eq!(&output[..$len], AsRef::<[u8]>::as_ref(&owned));
            assert_eq!(output[$len], 0x42);
            assert!(
                key.verifying_key()
                    .verify_with_context(message, &context, &output[..$len])
            );
        }
    };
}

#[cfg(feature = "ml-dsa")]
mod ml {
    use super::*;
    use lean_crypto::ml_dsa::{MlDsa44, MlDsa65, SigningKey};

    signing_buffers!(ml44, SigningKey::<MlDsa44>::from_seed(&[7; 32]), 2420);
    signing_buffers!(ml65, SigningKey::<MlDsa65>::from_seed(&[7; 32]), 3309);
}

#[cfg(feature = "slh-dsa")]
mod slh {
    use super::*;
    use lean_crypto::slh_dsa::{Shake128s, Shake256f, Shake256s, SigningKey};

    signing_buffers!(
        shake128s,
        SigningKey::<Shake128s>::new(&mut ChaCha20Rng::from_seed([7; 32])),
        7856
    );
    signing_buffers!(
        shake256s,
        SigningKey::<Shake256s>::new(&mut ChaCha20Rng::from_seed([7; 32])),
        29792
    );
    signing_buffers!(
        shake256f,
        SigningKey::<Shake256f>::new(&mut ChaCha20Rng::from_seed([7; 32])),
        49856
    );
}
