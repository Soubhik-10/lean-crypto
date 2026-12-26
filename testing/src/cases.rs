use crate::{Failure, check_verification};
use alloy_primitives::B256;
use lean_sphincs::Message;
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
        message: vec![0; lean_sphincs::MESSAGE_BYTES],
    };
    rng.fill_bytes(&mut case.secret_seed);
    rng.fill_bytes(&mut case.message);
    case
}

pub fn check_case(case: &Case, index: u64) -> Result<CaseStats, Failure> {
    let seed = B256::new(case.secret_seed);
    let message = Message::try_from(case.message.as_slice())
        .map_err(|_| Failure::new("message", "expected 36 bytes"))?;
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
    let n = index as usize;
    let bit = 1u8 << (index % 8);
    let fors_tree = n % 16;
    let offsets = [
        n % 18,
        18 + fors_tree * 198 + n % 18,
        18 + fors_tree * 198 + 18 + (n % 10) * 18 + n % 18,
        3186 + n % 4,
        3190 + n % 648,
        3838 + n % 90,
        3928 + n % 4,
        3932 + n % 648,
        4580 + n % 90,
        4670 + n % 4,
        4674 + n % 648,
        5322 + n % 324,
    ];
    let mut mutated = signature;
    for offset in offsets {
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
    wrong_key[n % 36] ^= bit;
    check_verification(
        &wrong_key,
        &message,
        signature.as_slice(),
        Some(false),
        "wrong key",
    )?;
    let mut wrong_message = message;
    wrong_message[n % 36] ^= bit;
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
    swapped.0.rotate_left(18);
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
    for length in [0, 17, 18, 3185, 3186, 3927, 3928, 4669, 4670, 5645] {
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
