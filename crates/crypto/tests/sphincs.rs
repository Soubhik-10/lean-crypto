//! Interoperability between the signing traits and the low-level API.

#![cfg(feature = "sphincs")]

use lean_crypto::{
    Scheme, Signer, Verifier,
    sphincs::{self, B256, Message, SigningKey, VerifyingKey},
};

#[test]
fn keys_match_the_low_level_api() {
    let seed = B256::repeat_byte(0x42);
    let signer = SigningKey::from_seed(&seed);
    let public_key = sphincs::key_gen(&seed);
    let key = VerifyingKey::from(public_key);
    let message = Message::repeat_byte(0x23);
    let signature = Signer::sign(&signer, &message).unwrap();

    assert_eq!(format!("{signer:?}"), "SigningKey { .. }");
    assert_eq!(signer.scheme(), Scheme::LeanSphincs160);
    assert_ne!(signer.scheme(), Scheme::LeanSphincs);
    assert_eq!(public_key.len(), 40);
    assert_eq!(message.len(), 40);
    assert_eq!(signature.len(), 6772);
    assert_eq!(key.scheme(), signer.scheme());
    assert_eq!(signer.verifying_key(), key);
    assert_eq!(key.as_ref(), public_key.as_slice());
    assert_eq!(signature, sphincs::sign(&seed, &message).unwrap());
    assert!(sphincs::verify(&public_key, &message, signature.as_ref()));
    assert!(key.verify(&message, signature.as_ref()));
    assert!(!key.verify(&Message::ZERO, signature.as_ref()));
    assert!(!key.verify(&message, &signature[1..]));
    assert!(!key.verify(&message, &signature[..5646]));

    let second = signer.sign(&Message::ZERO).unwrap();
    assert!(key.verify(&Message::ZERO, second.as_ref()));
    assert_eq!(signer.verifying_key(), key);
}
