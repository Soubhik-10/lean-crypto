use crate::{Failure, check_verification, fixtures};
use lean_sphincs::{MESSAGE_BYTES, Message, PUBLIC_KEY_BYTES, PublicKey, SIGNATURE_BYTES};

/// Raw encoding: public key (40 bytes), message (40 bytes), then signature.
/// Short headers are zero-padded so even empty inputs exercise the verifier.
pub fn check_wire(data: &[u8]) -> Result<bool, Failure> {
    let mut key = PublicKey::ZERO;
    let mut message = Message::ZERO;
    let (pk, rest) = data.split_at(data.len().min(PUBLIC_KEY_BYTES));
    let (msg, signature) = rest.split_at(rest.len().min(MESSAGE_BYTES));
    key[..pk.len()].copy_from_slice(pk);
    message[..msg.len()].copy_from_slice(msg);
    check_verification(&key, &message, signature, None, "wire")
}

/// First byte selects a valid fixture; each next four bytes describes an edit.
/// Unedited fixtures stay valid, keeping the deepest verification paths reachable.
pub fn check_mutated_fixture(data: &[u8]) -> Result<bool, Failure> {
    let cases = fixtures();
    let selected = usize::from(data.first().copied().unwrap_or_default()) % cases.len();
    let fixture = &cases[selected];
    let mut key = fixture.key;
    let mut message = fixture.message;
    let mut signature = fixture.signature.clone();
    for edit in data.get(1..).unwrap_or_default().chunks_exact(4).take(64) {
        let position = usize::from(u16::from_le_bytes([edit[1], edit[2]]));
        let value = edit[3];
        match edit[0] % 8 {
            0 => {
                if !signature.is_empty() {
                    let at = position % signature.len();
                    signature[at] ^= value | 1;
                }
            }
            1 => key[position % PUBLIC_KEY_BYTES] ^= value | 1,
            2 => message[position % MESSAGE_BYTES] ^= value | 1,
            3 => signature.truncate(position % (SIGNATURE_BYTES + 1)),
            4 => {
                if signature.len() < SIGNATURE_BYTES + 128 {
                    signature.extend(std::iter::repeat_n(value, 1 + position % 32));
                }
            }
            5 => {
                let at = [3760, 4664, 5568][position % 3];
                if let Some(counter) = signature.get_mut(at..at + 4) {
                    counter.copy_from_slice(&[edit[1], edit[2], value, value]);
                }
            }
            6 => key.0.rotate_left(20),
            _ => {
                if !signature.is_empty() {
                    let at = position % signature.len();
                    let end = (at + 20).min(signature.len());
                    signature[at..end].fill(value);
                }
            }
        }
    }
    let expected = (data.len() < 5).then_some(true);
    check_verification(&key, &message, &signature, expected, "mutated fixture")
}
