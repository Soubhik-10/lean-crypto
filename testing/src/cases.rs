use crate::{Failure, check_verification};
use alloy_primitives::B256;
use lean_sphincs::{MESSAGE_BYTES, Message, PUBLIC_KEY_BYTES};
use rand_chacha::{
    ChaCha20Rng,
    rand_core::{RngCore, SeedableRng},
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Case {
    pub secret_seed: [u8; 32],
    pub message: Vec<u8>,
}

#[derive(Clone, Copy, Debug, Default, Serialize)]
pub struct CaseStats {
    pub key_comparisons: u64,
    pub signature_comparisons: u64,
    pub verification_checks: u64,
    pub negative_cases: u64,
}

/// Each case has its own ChaCha20 stream, independent of thread count or sharding.
pub fn generated_case(master_seed: [u8; 32], index: u64) -> Case {
    let mut rng = ChaCha20Rng::from_seed(master_seed);
    rng.set_stream(index);
    let mut case = Case {
        secret_seed: [0; 32],
        message: vec![0; MESSAGE_BYTES],
    };
    rng.fill_bytes(&mut case.secret_seed);
    rng.fill_bytes(&mut case.message);
    case
}

// Advance the bit after each full sweep, even for field widths divisible by eight.
fn mutation(index: u64, start: usize, width: usize) -> (usize, u8) {
    let width = width as u64;
    (start + (index % width) as usize, 1 << ((index / width) % 8))
}

fn signature_mutations(index: u64) -> [(usize, u8); 12] {
    // Each 220-byte FORS opening contains one secret and ten authentication nodes.
    let opening = 20 + (index % 17) as usize * 220;
    let sibling = opening + 20 + (index / 17 % 10) as usize * 20;
    [
        mutation(index, 0, 20),
        mutation(index / 17, opening, 20),
        mutation(index / (17 * 10), sibling, 20),
        mutation(index, 3760, 4),
        mutation(index, 3764, 800),
        mutation(index, 4564, 100),
        mutation(index, 4664, 4),
        mutation(index, 4668, 800),
        mutation(index, 5468, 100),
        mutation(index, 5568, 4),
        mutation(index, 5572, 800),
        mutation(index, 6372, 400),
    ]
}

#[test]
fn mutation_cycle_reaches_every_bit() {
    let mut seen = [0; lean_sphincs::SIGNATURE_BYTES];
    // Check each field within its own cycle. Extra sweeps of shorter fields
    // during the FORS cycle must not mask a repeated bit.
    let widths = [20, 340, 3400, 4, 800, 100, 4, 800, 100, 4, 800, 400];
    for index in 0..17 * 10 * 20 * 8 {
        for ((offset, bit), width) in signature_mutations(index).into_iter().zip(widths) {
            if index < width * 8 {
                assert_eq!(seen[offset] & bit, 0, "repeated bit at byte {offset}");
                seen[offset] |= bit;
            }
        }
    }
    assert!(seen.iter().all(|&bits| bits == u8::MAX));
    for width in [PUBLIC_KEY_BYTES, MESSAGE_BYTES] {
        let mut seen = vec![0; width];
        for index in 0..width as u64 * 8 {
            let (offset, bit) = mutation(index, 0, width);
            seen[offset] |= bit;
        }
        assert!(seen.iter().all(|&bits| bits == u8::MAX));
    }
}

pub fn check_case(case: &Case, index: u64) -> Result<CaseStats, Failure> {
    let seed = B256::new(case.secret_seed);
    let message = Message::try_from(case.message.as_slice())
        .map_err(|_| Failure::new("message", format!("expected {MESSAGE_BYTES} bytes")))?;
    let key = lean_sphincs::key_gen(&seed);
    let reference_key = reference_sphincs::key_gen(&case.secret_seed).to_bytes();
    if key.0 != reference_key {
        return Err(Failure::bytes("key generation", &key.0, &reference_key));
    }
    let signature =
        lean_sphincs::sign(&seed, &message).map_err(|e| Failure::new("signing", e.to_string()))?;
    let reference_signature = reference_sphincs::sign(&case.secret_seed, &message.0).to_bytes();
    if signature.as_slice() != reference_signature {
        return Err(Failure::bytes(
            "deterministic signature",
            signature.as_slice(),
            &reference_signature,
        ));
    }
    let mut stats = CaseStats {
        key_comparisons: 1,
        signature_comparisons: 1,
        ..CaseStats::default()
    };
    for bytes in [signature.as_slice(), reference_signature.as_slice()] {
        check_verification(&key, &message, bytes, Some(true), "cross verification")?;
        stats.verification_checks += 2;
    }
    // Repeat a sample of complete signing operations; an RNG was never supplied.
    if index.is_multiple_of(64) {
        let repeated = lean_sphincs::sign(&seed, &message)
            .map_err(|e| Failure::new("repeat signing", e.to_string()))?;
        let repeated_reference = reference_sphincs::sign(&case.secret_seed, &message.0).to_bytes();
        if repeated != signature {
            return Err(Failure::bytes(
                "repeat signing",
                repeated.as_slice(),
                signature.as_slice(),
            ));
        }
        if repeated_reference != reference_signature {
            return Err(Failure::bytes(
                "repeat reference signing",
                &repeated_reference,
                &reference_signature,
            ));
        }
        stats.signature_comparisons += 2;
    }
    // Every major field is tested on every generated valid signature.
    let mut mutated = signature;
    for (offset, bit) in signature_mutations(index) {
        mutated[offset] ^= bit;
        check_verification(
            &key,
            &message,
            mutated.as_slice(),
            Some(false),
            &format!("signature mutation at {offset}"),
        )?;
        mutated[offset] ^= bit;
        stats.negative_cases += 1;
        stats.verification_checks += 2;
    }
    let mut wrong_key = key;
    let (offset, bit) = mutation(index, 0, PUBLIC_KEY_BYTES);
    wrong_key[offset] ^= bit;
    check_verification(
        &wrong_key,
        &message,
        signature.as_slice(),
        Some(false),
        "wrong key",
    )?;
    let mut wrong_message = message;
    let (offset, bit) = mutation(index, 0, MESSAGE_BYTES);
    wrong_message[offset] ^= bit;
    check_verification(
        &key,
        &wrong_message,
        signature.as_slice(),
        Some(false),
        "wrong message",
    )?;
    stats.negative_cases += 2;
    stats.verification_checks += 4;
    let mut swapped = key;
    swapped.0.rotate_left(20);
    if swapped != key {
        check_verification(
            &swapped,
            &message,
            signature.as_slice(),
            Some(false),
            "swapped public-key halves",
        )?;
        stats.negative_cases += 1;
        stats.verification_checks += 2;
    }
    for length in [0, 19, 20, 3759, 3760, 4663, 4664, 5567, 5568, 6771] {
        check_verification(
            &key,
            &message,
            &signature[..length],
            Some(false),
            "truncated signature",
        )?;
        stats.negative_cases += 1;
        stats.verification_checks += 2;
    }
    let mut extended = signature.to_vec();
    extended.extend_from_slice(&[0, 0xff, 1]);
    check_verification(&key, &message, &extended, Some(false), "extended signature")?;
    stats.negative_cases += 1;
    stats.verification_checks += 2;
    Ok(stats)
}
