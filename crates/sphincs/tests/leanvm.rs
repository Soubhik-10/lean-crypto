//! Differential checks against the immutable bindings-v0.23.0-beta.3 reference.

use lean_sphincs::{B256, Message, PublicKey, SIGNATURE_BYTES, key_gen, sign, verify};

#[test]
fn matches_reference_keys_signatures_and_rejections() {
    assert_eq!(SIGNATURE_BYTES, reference_sphincs::SIG_SIZE);
    for pattern in [0u8, 1, 255] {
        let seed = B256::new(core::array::from_fn(|i| {
            (i as u8).wrapping_mul(37).wrapping_add(pattern)
        }));
        let message = Message::new(core::array::from_fn(|i| {
            (i as u8).wrapping_mul(7).wrapping_add(pattern)
        }));
        let expected_key = reference_sphincs::key_gen(&seed.0);
        let key = key_gen(&seed);
        assert_eq!(key, PublicKey::new(expected_key.to_bytes()));
        let expected_signature = reference_sphincs::sign(&seed.0, &message.0);
        let expected = expected_signature.to_bytes();
        let signature = sign(&seed, &message).unwrap();
        assert_eq!(signature.as_slice(), expected);
        assert!(verify(&key, &message, &expected));
        assert!(reference_sphincs::verify(
            &expected_key,
            &message.0,
            &expected_signature,
        ));

        // Exercise every serialized region, including the partial final WOTS window.
        for offset in [
            0, 18, 215, 3185, 3186, 3190, 3837, 3928, 4580, 4670, 5322, 5645,
        ] {
            let mut mutated = expected;
            mutated[offset] ^= 1;
            assert_eq!(
                verify(&key, &message, &mutated),
                reference_sphincs::verify(
                    &expected_key,
                    &message.0,
                    &reference_sphincs::LeanSphincsSignature::from_bytes(&mutated),
                ),
                "seed pattern {pattern}, signature byte {offset}",
            );
            assert!(!verify(&key, &message, &mutated));
        }
    }
}
