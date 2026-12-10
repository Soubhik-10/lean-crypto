//! Thin benchmark adapters; wire cases include parsing or serialization.

use alloy_primitives::B256;
use lean_sphincs::{Message, PublicKey as NativePublicKey, Signature};
pub use reference_sphincs::{
    LeanSphincsPublicKey as PublicKey, LeanSphincsSignature as ParsedSignature,
    verify as verify_parsed,
};

pub fn key_gen(seed: &B256) -> NativePublicKey {
    NativePublicKey::new(reference_sphincs::key_gen(&seed.0).to_bytes())
}

pub fn sign(seed: &B256, message: &Message) -> lean_sphincs::Signature {
    lean_sphincs::Signature::new(reference_sphincs::sign(&seed.0, &message.0).to_bytes())
}

pub fn verify(key: &NativePublicKey, message: &Message, signature: &[u8]) -> bool {
    let Ok(bytes) = signature.try_into() else {
        return false;
    };
    verify_parsed(
        &PublicKey::from_bytes(&key.0),
        &message.0,
        &ParsedSignature::from_bytes(bytes),
    )
}

pub fn fixtures() -> [(B256, Message, Signature); 3] {
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let message = Message::new(core::array::from_fn(|i| (7 * i + 3) as u8));
    let mut known =
        include_str!("../../crates/lean-sphincs/tests/vectors/known_answer.hex").lines();
    assert_eq!(
        key_gen(&seed),
        known.next().unwrap().parse::<NativePublicKey>().unwrap()
    );
    let expected = known.next().unwrap().parse::<Signature>().unwrap();
    assert_eq!(sign(&seed, &message), expected);
    [
        (seed, message, expected),
        (B256::ZERO, message, sign(&B256::ZERO, &message)),
        (seed, Message::ZERO, sign(&seed, &Message::ZERO)),
    ]
}
