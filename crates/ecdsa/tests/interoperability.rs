//! Independent implementation agreement, scalar boundaries and strict SEC1 parsing.

#![cfg(any(feature = "p384", feature = "p521"))]

use hex_literal::hex;
use rand_chacha::{
    ChaCha20Rng,
    rand_core::{SeedableRng, TryCryptoRng, TryRng, UnwrapErr},
};
use signature::{
    RandomizedSigner, Verifier,
    hazmat::{PrehashVerifier, RandomizedPrehashSigner},
};

// A test-only stream for checking rejection sampling. Never use it for real keys.
struct Candidates<const N: usize> {
    values: [[u8; N]; 3],
    used: usize,
}

impl<const N: usize> TryRng for Candidates<N> {
    type Error = std::io::Error;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        unreachable!("the sampler must fill an encoded scalar")
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        unreachable!("the sampler must fill an encoded scalar")
    }

    fn try_fill_bytes(&mut self, output: &mut [u8]) -> Result<(), Self::Error> {
        let value = self.values.get(self.used);
        self.used += 1;
        let Some(value) = value else {
            // Simulate a source that fails after partially filling the entropy buffer.
            output[0] = 0x5a;
            return Err(std::io::Error::other("test RNG exhausted"));
        };
        output.copy_from_slice(value);
        Ok(())
    }
}

impl<const N: usize> TryCryptoRng for Candidates<N> {}

fn minus_one(mut bytes: Vec<u8>) -> Vec<u8> {
    for byte in bytes.iter_mut().rev() {
        let (value, borrow) = byte.overflowing_sub(1);
        *byte = value;
        if !borrow {
            break;
        }
    }
    bytes
}

fn subtract(order: &[u8], value: &[u8]) -> Vec<u8> {
    let mut result = order.to_vec();
    let mut borrow = 0u16;
    for (out, byte) in result.iter_mut().zip(value).rev() {
        let difference = u16::from(*out).wrapping_sub(u16::from(*byte) + borrow);
        *out = difference as u8;
        borrow = difference >> 15;
    }
    assert_eq!(borrow, 0);
    result
}

macro_rules! check_curve {
    ($curve:ident, $reference:ident, $order:expr, $prime:expr) => {{
        use lean_ecdsa::$curve as curve;
        use $reference::ecdsa::{
            Signature as ReferenceSignature, SigningKey as ReferenceKey,
            VerifyingKey as ReferencePublic,
        };
        let order = $order;
        let prime = $prime;
        let width = curve::SECRET_KEY_BYTES;
        let mut rng = ChaCha20Rng::from_seed([29; 32]);
        // Set only the bottom row of the comb, isolating each table entry.
        let rows = (width * 8 - order[0].leading_zeros() as usize).div_ceil(3);
        for digit in 1..8u8 {
            let mut scalar = [0; curve::SECRET_KEY_BYTES];
            for column in 0..3 {
                let bit = column * rows;
                scalar[width - 1 - bit / 8] |= ((digit >> column) & 1) << (bit % 8);
            }
            let key = curve::SigningKey::from_slice(&scalar).unwrap();
            let reference = ReferenceKey::from_slice(&scalar).unwrap();
            assert_eq!(
                key.verifying_key().to_sec1_point(false).as_bytes(),
                reference.verifying_key().to_sec1_point(false).as_bytes(),
                "fixed-generator digit {digit}"
            );
        }
        let mut one = [0; curve::SECRET_KEY_BYTES];
        one[width - 1] = 1;
        let mut two = one;
        two[width - 1] = 2;
        let mut candidates = Candidates {
            values: [[0; curve::SECRET_KEY_BYTES], order, one],
            used: 0,
        };
        let sampled = curve::key_gen(&mut UnwrapErr(&mut candidates));
        assert_eq!(sampled.to_bytes(), one);
        assert!(
            format!("{sampled:?}")
                == format!(
                    "SigningKey {{ scalar: \"[REDACTED]\", public: {:?} }}",
                    sampled.verifying_key()
                )
        );
        assert!(sampled.sign_prehash_with_rng(&mut candidates, &[]).is_err());
        assert_eq!(candidates.used, 3);
        assert!(
            sampled
                .try_sign_with_rng(&mut candidates, b"message")
                .is_err()
        );
        assert_eq!(candidates.used, 4);
        assert!(
            sampled
                .sign_prehash_with_rng(&mut candidates, &[0; curve::DIGEST_BYTES])
                .is_err()
        );
        assert_eq!(candidates.used, 5);
        let mut nonsquare = vec![0; width + 1];
        nonsquare[0] = 2;
        let rejected_x = (0..32u8).find(|x| {
            nonsquare[width] = *x;
            ReferencePublic::from_sec1_bytes(&nonsquare).is_err()
        });
        assert!(
            rejected_x.is_some(),
            "the parser test needs a nonsquare RHS"
        );
        for prefix in [2, 3] {
            nonsquare[0] = prefix;
            assert!(curve::VerifyingKey::from_sec1_bytes(&nonsquare).is_err());
        }
        for invalid in [
            &[0; curve::SECRET_KEY_BYTES][..],
            order.as_slice(),
            &[0xff; curve::SECRET_KEY_BYTES][..],
            &one[1..],
        ] {
            assert!(curve::SigningKey::from_slice(invalid).is_err());
        }
        let bytes = core::array::from_fn::<_, 96, _>(|i| i as u8);
        let reference = ReferenceKey::from_slice(&one).unwrap();
        let mut reference_rng = rng.clone();
        let digest = curve::DIGEST_BYTES;
        for len in (digest - 1..=width + 1).chain([96]) {
            let prehash = &bytes[..len];
            let signed = sampled.sign_prehash_with_rng(&mut rng, prehash).unwrap();
            let expected: ReferenceSignature = reference
                .sign_prehash_with_rng(&mut reference_rng, prehash)
                .unwrap();
            assert_eq!(signed.to_bytes().as_slice(), expected.to_bytes().as_slice());
            sampled
                .verifying_key()
                .verify_prehash(prehash, &signed)
                .unwrap();
        }
        // A one-byte zero prehash has the same integer value as an empty slice.
        let zero = sampled.sign_prehash_with_rng(&mut rng, &[0]).unwrap();
        sampled.verifying_key().verify_prehash(&[0], &zero).unwrap();
        assert!(sampled.verifying_key().verify_prehash(&[], &zero).is_err());
        let random = curve::key_gen(&mut rng).to_bytes();
        let cases = [
            one.to_vec(),
            two.to_vec(),
            minus_one(order.to_vec()),
            random.to_vec(),
        ];
        let long_message = [0xa5; 257];
        let messages = [
            b"".as_slice(),
            b"sample".as_slice(),
            long_message.as_slice(),
            b"native/reference".as_slice(),
        ];
        for (secret, message) in cases.iter().zip(messages) {
            let key = curve::SigningKey::from_slice(secret).unwrap();
            let reference = ReferenceKey::from_slice(secret).unwrap();
            let public = key.verifying_key().to_sec1_point(false);
            let compressed = key.verifying_key().to_sec1_point(true);
            assert_eq!(
                public.as_bytes(),
                reference.verifying_key().to_sec1_point(false).as_bytes()
            );
            assert_eq!(
                compressed.as_bytes(),
                reference.verifying_key().to_sec1_point(true).as_bytes()
            );
            let mut reference_rng = rng.clone();
            let signed = key.try_sign_with_rng(&mut rng, message).unwrap();
            let expected: ReferenceSignature = reference
                .try_sign_with_rng(&mut reference_rng, message)
                .unwrap();
            assert_eq!(signed.to_bytes().as_slice(), expected.to_bytes().as_slice());
            let der = signed.to_der();
            assert_eq!(der.as_bytes(), expected.to_der().as_bytes());
            assert_eq!(curve::Signature::from_der(der.as_bytes()).unwrap(), signed);
            let signed = signed.to_bytes();
            reference
                .verifying_key()
                .verify(message, &ReferenceSignature::from_slice(&signed).unwrap())
                .unwrap();
            let reference_signature: ReferenceSignature =
                reference.try_sign_with_rng(&mut rng, message).unwrap();
            for encoded in [public.as_bytes(), compressed.as_bytes()] {
                assert!(curve::verify(
                    encoded,
                    message,
                    &reference_signature.to_bytes()
                ));
                assert!(curve::verify(encoded, message, &signed));
                assert_eq!(
                    curve::VerifyingKey::from_sec1_bytes(encoded)
                        .unwrap()
                        .to_sec1_point(false)
                        .as_bytes(),
                    public.as_bytes()
                );
            }
            let mut opposite_s = signed;
            opposite_s[width..].copy_from_slice(&subtract(&order, &signed[width..]));
            assert!(curve::verify(public.as_bytes(), message, &opposite_s));
            reference
                .verifying_key()
                .verify(
                    message,
                    &ReferenceSignature::from_slice(&opposite_s).unwrap(),
                )
                .unwrap();

            for scalar in [
                &[0; curve::SECRET_KEY_BYTES][..],
                order.as_slice(),
                &[0xff; curve::SECRET_KEY_BYTES][..],
            ] {
                for half in [0, width] {
                    let mut malformed = signed;
                    malformed[half..half + width].copy_from_slice(scalar);
                    assert!(curve::Signature::from_slice(&malformed).is_err());
                    assert!(!curve::verify(public.as_bytes(), message, &malformed));
                }
            }
            for coordinate in [1, 1 + width] {
                let mut malformed = public.as_bytes().to_vec();
                malformed[coordinate..coordinate + width].copy_from_slice(&prime);
                assert!(curve::VerifyingKey::from_sec1_bytes(&malformed).is_err());
            }
            let mut malformed = compressed.as_bytes().to_vec();
            malformed[1..].copy_from_slice(&prime);
            assert!(curve::VerifyingKey::from_sec1_bytes(&malformed).is_err());
            if width == 66 {
                let mut malformed = compressed.as_bytes().to_vec();
                malformed[1] |= 2;
                assert!(curve::VerifyingKey::from_sec1_bytes(&malformed).is_err());
                let mut malformed = secret.to_vec();
                malformed[0] |= 2;
                assert!(curve::SigningKey::from_slice(&malformed).is_err());
                for half in [0, width] {
                    let mut malformed = signed;
                    malformed[half] |= 2;
                    assert!(curve::Signature::from_slice(&malformed).is_err());
                }
            }
            let mut off_curve = public.as_bytes().to_vec();
            off_curve[width * 2] ^= 1;
            assert!(curve::VerifyingKey::from_sec1_bytes(&off_curve).is_err());
            let mut hybrid = public.as_bytes().to_vec();
            hybrid[0] = 6 | (hybrid[width * 2] & 1);
            let mut extended = public.as_bytes().to_vec();
            extended.push(0);
            let mut extended_compressed = compressed.as_bytes().to_vec();
            extended_compressed.push(0);
            for malformed in [
                &[0][..],
                &public.as_bytes()[1..],
                &compressed.as_bytes()[..width],
                extended_compressed.as_slice(),
                hybrid.as_slice(),
                extended.as_slice(),
            ] {
                assert!(curve::VerifyingKey::from_sec1_bytes(malformed).is_err());
            }
        }
    }};
}

#[test]
fn native_curves_match_reference_and_enforce_encodings() {
    #[cfg(feature = "p384")]
    check_curve!(
        p384,
        p384_reference,
        hex!(
            "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973"
        ),
        hex!(
            "fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffff0000000000000000ffffffff"
        )
    );
    #[cfg(feature = "p521")]
    check_curve!(
        p521,
        p521_reference,
        hex!(
            "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409"
        ),
        hex!(
            "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"
        )
    );
}
