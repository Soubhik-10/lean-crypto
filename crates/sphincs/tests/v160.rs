//! Pinned bindings-v0.25.0 signing and verification interoperability.

#![cfg(feature = "v160")]

use alloy_primitives::hex;
use lean_sphincs::{B256, v160};

#[test]
fn matches_v25_vectors_and_authenticates_the_complete_encoding() {
    let mut lines = include_str!("vectors/v160/known_answer.hex").lines();
    let public_key = v160::PublicKey::from_slice(&hex::decode(lines.next().unwrap()).unwrap());
    let expected = hex::decode(lines.next().unwrap()).unwrap();
    assert!(lines.next().is_none());
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let message = v160::Message::new(core::array::from_fn(|i| (7 * i + 3) as u8));
    let signer = v160::SigningKey::from_seed(&seed);

    assert_eq!(v160::key_gen(&seed), public_key);
    assert_eq!(signer.public_key(), public_key);
    let signature = signer.sign(&message).unwrap();
    assert_eq!(signature.as_slice(), expected);
    assert_eq!(v160::sign(&seed, &message).unwrap(), signature);
    assert!(v160::verify(&public_key, &message, signature.as_slice()));

    // The reference message includes nonzero bytes in every position after byte 31.
    for offset in 0..40 {
        let mut changed_key = public_key;
        changed_key[offset] ^= 1;
        assert!(
            !v160::verify(&changed_key, &message, &expected),
            "key {offset}"
        );
        let mut changed_message = message;
        changed_message[offset] ^= 1;
        assert!(
            !v160::verify(&public_key, &changed_message, &expected),
            "message {offset}"
        );
    }
    let mut second_message = message;
    second_message[39] ^= 1;
    let second_signature = signer.sign(&second_message).unwrap();
    assert_ne!(second_signature, signature);
    assert!(v160::verify(
        &public_key,
        &second_message,
        second_signature.as_slice()
    ));

    // Exercise the randomizer, FORS, counters, WOTS, paths and top-tree surrogates.
    for offset in [
        0, 19, 20, 239, 3759, 3760, 3763, 3764, 4563, 4564, 4663, 4664, 4667, 4668, 5467, 5468,
        5567, 5568, 5571, 5572, 6371, 6372, 6571, 6572, 6771,
    ] {
        let mut changed = expected.clone();
        changed[offset] ^= 1;
        assert!(
            !v160::verify(&public_key, &message, &changed),
            "signature {offset}"
        );
    }
    for length in [0, 19, 20, 3759, 3760, 4663, 4664, 5567, 5568, 6771] {
        assert!(!v160::verify(&public_key, &message, &expected[..length]));
    }
    let mut extended = expected.clone();
    extended.push(0);
    assert!(!v160::verify(&public_key, &message, &extended));

    // The two supported versions have different typed encodings and wire lengths.
    let mut old_lines = include_str!("vectors/known_answer.hex").lines();
    let old_key =
        lean_sphincs::PublicKey::from_slice(&hex::decode(old_lines.next().unwrap()).unwrap());
    let old_signature = hex::decode(old_lines.next().unwrap()).unwrap();
    let old_message = lean_sphincs::Message::new(core::array::from_fn(|i| (7 * i + 3) as u8));
    assert!(!v160::verify(&public_key, &message, &old_signature));
    assert!(!lean_sphincs::verify(&old_key, &old_message, &expected));
    assert!(v160::PublicKey::try_from(old_key.as_slice()).is_err());
    assert!(v160::Message::try_from(old_message.as_slice()).is_err());

    let mut fields = include_str!("vectors/v160/independent.hex").split_whitespace();
    assert_eq!(fields.next(), Some("python_key0_0"));
    assert_eq!(fields.next(), Some("accept"));
    let key = v160::PublicKey::from_slice(&hex::decode(fields.next().unwrap()).unwrap());
    let message = v160::Message::from_slice(&hex::decode(fields.next().unwrap()).unwrap());
    let signature = hex::decode(fields.next().unwrap()).unwrap();
    assert!(fields.next().is_none());
    assert!(v160::verify(&key, &message, &signature));
}
