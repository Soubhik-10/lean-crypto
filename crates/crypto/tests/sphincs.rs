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
    let key = VerifyingKey(sphincs::key_gen(&seed));
    let message = Message::repeat_byte(0x23);
    let signature = signer.sign(&message).unwrap();

    assert_eq!(format!("{signer:?}"), "SigningKey { .. }");
    assert_eq!(signer.scheme(), Scheme::LeanSphincs);
    assert_eq!(key.scheme(), signer.scheme());
    assert_eq!(signer.verifying_key(), key);
    assert!(sphincs::verify(&key.0, &message, signature.as_ref()));
    assert!(key.verify(&message, signature.as_ref()));
    assert!(!key.verify(&Message::ZERO, signature.as_ref()));
    assert!(!key.verify(&message, &signature[1..]));
}
