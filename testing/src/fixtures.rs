use alloy_primitives::hex;
use lean_sphincs::{Message, PublicKey};
use std::sync::OnceLock;

pub struct Fixture {
    pub key: PublicKey,
    pub message: Message,
    pub signature: Vec<u8>,
}

pub fn fixtures() -> &'static [Fixture] {
    static FIXTURES: OnceLock<Vec<Fixture>> = OnceLock::new();
    FIXTURES.get_or_init(|| {
        let mut lines =
            include_str!("../../crates/lean-sphincs/tests/vectors/known_answer.hex").lines();
        let key = hex::decode(lines.next().unwrap()).unwrap();
        vec![Fixture {
            key: PublicKey::try_from(key.as_slice()).unwrap(),
            message: Message::new(core::array::from_fn(|i| (7 * i + 3) as u8)),
            signature: hex::decode(lines.next().unwrap()).unwrap(),
        }]
    })
}
