//! Application-facing key generation and signature agreement for both matrix widths.

use core::convert::Infallible;
use lean_ml_dsa::{SigningKey, VerifyingKey, rand_core};
use signature::Keypair;

struct FixedEntropy([u8; 32]);

impl rand_core::TryRng for FixedEntropy {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        unreachable!("randomized signing reads exactly one entropy buffer")
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        unreachable!("randomized signing reads exactly one entropy buffer")
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Self::Error> {
        dest.copy_from_slice(&self.0);
        Ok(())
    }
}

impl rand_core::TryCryptoRng for FixedEntropy {}

macro_rules! check_parameters {
    ($name:ident, $native:ty, $reference:ty) => {
        #[test]
        fn $name() {
            for (seed, context) in [([0; 32], &[][..]), ([91; 32], &[8; 255][..])] {
                let message = [0xab; 135];
                let key = SigningKey::<$native>::from_seed(&seed);
                let reference = ml_dsa::SigningKey::<$reference>::from_seed(&seed.into());
                let public = key.verifying_key();
                assert_eq!(
                    public.as_ref(),
                    reference.verifying_key().encode().as_slice()
                );

                let imported = VerifyingKey::<$native>::try_from(public.as_ref()).unwrap();
                let frame = [0, context.len() as u8];
                let framed = [&frame[..], context, &message[..]];

                let deterministic = key.sign_with_context(&message, context).unwrap();
                let expected = reference
                    .expanded_key()
                    .sign_internal(&framed, &[0; 32].into());
                assert_eq!(deterministic.as_slice(), expected.encode().as_slice());
                assert!(imported.verify_with_context(&message, context, deterministic.as_slice()));

                let entropy = [0x2e; 32];
                let hedged = key
                    .sign_randomized(&message, context, &mut FixedEntropy(entropy))
                    .unwrap();
                let expected = reference
                    .expanded_key()
                    .sign_internal(&framed, &entropy.into());
                assert_eq!(hedged.as_slice(), expected.encode().as_slice());
                assert!(imported.verify_with_context(&message, context, hedged.as_slice()));
            }
        }
    };
}

check_parameters!(ml_dsa_44, lean_ml_dsa::MlDsa44, ml_dsa::MlDsa44);
check_parameters!(ml_dsa_65, lean_ml_dsa::MlDsa65, ml_dsa::MlDsa65);
