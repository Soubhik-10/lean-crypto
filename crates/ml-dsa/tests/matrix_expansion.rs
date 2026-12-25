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
    ($name:ident, $native:ty, $reference:ty, $omega:expr, $rows:expr) => {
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

                let hint_offset = deterministic.len() - $omega - $rows;
                for case in 0..7 {
                    let mut malformed = deterministic.clone();
                    let hints = &mut malformed[hint_offset..];
                    hints.fill(0);
                    match case {
                        // Duplicate positions within one row.
                        0 => hints[$omega..].fill(2),
                        // Decreasing cumulative row counts.
                        1 => hints[$omega] = 1,
                        // Cumulative count beyond the position buffer.
                        2 => hints[$omega] = $omega as u8 + 1,
                        // Nonzero padding after the final position.
                        3 => hints[$omega - 1] = 1,
                        // Distinct positions must be increasing.
                        4 => {
                            hints[0] = 2;
                            hints[1] = 1;
                            hints[$omega..].fill(2);
                        }
                        // A canonical, maximally dense row with a wrong challenge.
                        5 => {
                            for (i, position) in hints[..$omega].iter_mut().enumerate() {
                                *position = i as u8;
                            }
                            hints[$omega..].fill($omega as u8);
                        }
                        // A canonical empty hint with a wrong challenge.
                        6 => {}
                        _ => unreachable!(),
                    }
                    assert!(!imported.verify_with_context(&message, context, &malformed));
                }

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

check_parameters!(ml_dsa_44, lean_ml_dsa::MlDsa44, ml_dsa::MlDsa44, 80, 4);
check_parameters!(ml_dsa_65, lean_ml_dsa::MlDsa65, ml_dsa::MlDsa65, 55, 6);
