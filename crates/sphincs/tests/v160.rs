//! Signing and verification interoperability with the pinned leanVM reference.

mod common;

use alloy_primitives::hex;
use lean_sphincs::{B256, v160};

#[test]
fn signing_matches_reference_and_reuses_the_cached_tree() {
    let (public_key, message, expected) = common::known_answer();
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let signer = v160::SigningKey::from_seed(&seed);
    assert!(format!("{signer:?}") == "SigningKey { .. }");

    assert_eq!(v160::key_gen(&seed), public_key);
    assert_eq!(signer.public_key(), public_key);
    let signature = signer.sign(&message).unwrap();
    assert_eq!(signature.as_slice(), expected);
    assert_eq!(lean_sphincs::sign(&seed, &message).unwrap(), signature);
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
        let pool = lean_sphincs::ThreadPoolBuilder::new()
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
fn rejects_beta3_key_message_and_signature() {
    let (public_key, message, _) = common::known_answer();
    let mut lines = include_str!("vectors/known_answer.hex").lines();
    let old_key = hex::decode(lines.next().unwrap()).unwrap();
    let old_signature = hex::decode(lines.next().unwrap()).unwrap();
    assert_eq!((old_key.len(), old_signature.len()), (36, 5646));
    // Both fixtures use the same message pattern, with different lengths.
    assert!(v160::PublicKey::try_from(old_key.as_slice()).is_err());
    assert!(v160::Message::try_from(&message[..36]).is_err());
    assert!(!v160::verify(&public_key, &message, &old_signature));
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
