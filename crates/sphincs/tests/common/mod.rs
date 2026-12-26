use alloy_primitives::hex;
use lean_sphincs::{Message, PublicKey};

pub(crate) fn known_answer() -> (PublicKey, Message, Vec<u8>) {
    let mut lines = include_str!("../vectors/v160/known_answer.hex").lines();
    let key = hex::decode(lines.next().unwrap()).unwrap();
    let signature = hex::decode(lines.next().unwrap()).unwrap();
    assert!(lines.next().is_none());
    (
        PublicKey::try_from(key.as_slice()).unwrap(),
        Message::new(core::array::from_fn(|i| (7 * i + 3) as u8)),
        signature,
    )
}
