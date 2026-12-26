//! Pinned bindings-v0.25.0 signing and verification interoperability.

#![cfg(feature = "v160")]

mod common;

use alloy_primitives::hex;
use lean_sphincs::{B256, v160};

fn known_answer() -> (v160::PublicKey, v160::Message, Vec<u8>) {
    let mut lines = include_str!("vectors/v160/known_answer.hex").lines();
    let public_key = v160::PublicKey::from_slice(&hex::decode(lines.next().unwrap()).unwrap());
    let expected = hex::decode(lines.next().unwrap()).unwrap();
    assert!(lines.next().is_none());
    let message = v160::Message::new(core::array::from_fn(|i| (7 * i + 3) as u8));
    (public_key, message, expected)
}

#[test]
fn signing_matches_v25_and_reuses_the_cached_tree() {
    let (public_key, message, expected) = known_answer();
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let signer = v160::SigningKey::from_seed(&seed);
    assert!(format!("{signer:?}") == "SigningKey { .. }");

    assert_eq!(v160::key_gen(&seed), public_key);
    assert_eq!(signer.public_key(), public_key);
    let signature = signer.sign(&message).unwrap();
    assert_eq!(signature.as_slice(), expected);
    assert_eq!(v160::sign(&seed, &message).unwrap(), signature);
    assert!(v160::verify(&public_key, &message, signature.as_slice()));

    let mut second_message = message;
    second_message[39] ^= 1;
    let second_signature = signer.sign(&second_message).unwrap();
    assert!(v160::verify(
        &public_key,
        &second_message,
        second_signature.as_slice()
    ));

    #[cfg(feature = "v160-parallel")]
    for workers in [1, 2, 4] {
        let pool = v160::ThreadPoolBuilder::new()
            .num_threads(workers)
            .build()
            .unwrap();
        assert_eq!(signer.sign_parallel(&message, &pool), Ok(signature));
        assert_eq!(
            signer.sign_parallel(&second_message, &pool),
            Ok(second_signature)
        );
    }
}

#[test]
fn every_key_message_and_signature_byte_is_authenticated() {
    let (public_key, message, mut expected) = known_answer();
    assert!(v160::verify(&public_key, &message, &expected));
    // The reference message includes nonzero bytes in every position after byte 31.
    for offset in 0..message.len() {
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
    for offset in 0..expected.len() {
        expected[offset] ^= 1;
        assert!(
            !v160::verify(&public_key, &message, &expected),
            "signature {offset}"
        );
        expected[offset] ^= 1;
    }
}

#[test]
fn rejects_wrong_lengths_and_mismatched_formats() {
    let (public_key, message, mut expected) = known_answer();
    let (old_key, old_message, old_signature) = common::known_answer();
    assert!(!v160::verify(&public_key, &message, &old_signature));
    assert!(!lean_sphincs::verify(&old_key, &old_message, &expected));
    assert!(v160::PublicKey::try_from(old_key.as_slice()).is_err());
    assert!(v160::Message::try_from(old_message.as_slice()).is_err());

    assert!(!v160::verify(
        &public_key,
        &message,
        &expected[..v160::SIGNATURE_BYTES - 1]
    ));
    expected.push(0);
    assert!(!v160::verify(&public_key, &message, &expected));
}

#[test]
fn independent_reference_verdicts() {
    let cases = include_str!("vectors/v160/independent.hex");
    assert_eq!(cases.lines().count(), 9);
    for line in cases.lines() {
        let mut fields = line.split_whitespace();
        let name = fields.next().unwrap();
        let accept = match fields.next().unwrap() {
            "accept" => true,
            "reject" => false,
            _ => panic!("invalid verdict for {name}"),
        };
        let key = v160::PublicKey::from_slice(&hex::decode(fields.next().unwrap()).unwrap());
        let message = v160::Message::from_slice(&hex::decode(fields.next().unwrap()).unwrap());
        let signature = hex::decode(fields.next().unwrap()).unwrap();
        assert!(fields.next().is_none());
        assert_eq!(signature.len(), v160::SIGNATURE_BYTES, "{name}");
        assert_eq!(v160::verify(&key, &message, &signature), accept, "{name}");
    }
}
