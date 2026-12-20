mod reference;

// Never mix runtime dispatch with the fixed-backend series.
#[cfg(feature = "fast-keccak")]
#[path = "codspeed_cases.rs"]
mod fast_keccak;

#[cfg(not(feature = "fast-keccak"))]
#[cfg(all(not(feature = "asm-keccak"), not(target_feature = "avx2")))]
#[path = "codspeed_cases.rs"]
mod portable;

#[cfg(not(feature = "fast-keccak"))]
#[cfg(all(feature = "asm-keccak", not(target_feature = "avx2")))]
#[path = "codspeed_cases.rs"]
mod assembly;

#[cfg(not(feature = "fast-keccak"))]
#[cfg(all(not(feature = "asm-keccak"), target_feature = "avx2"))]
#[path = "codspeed_cases.rs"]
mod portable_avx2;

#[cfg(not(feature = "fast-keccak"))]
#[cfg(all(feature = "asm-keccak", target_feature = "avx2"))]
#[path = "codspeed_cases.rs"]
mod assembly_avx2;

// Fail the CI build if compiler flags stop selecting the intended code path.
const _: () = {
    if let Some(expected) = option_env!("LEAN_SPHINCS_EXPECT_AVX2") {
        let bytes = expected.as_bytes();
        assert!(bytes.len() == 1 && (bytes[0] == b'0' || bytes[0] == b'1'));
        assert!(
            cfg!(target_feature = "avx2") == (bytes[0] == b'1'),
            "benchmark target does not match the CI AVX2 configuration",
        );
    }
};

use alloy_primitives::B256;
use evm2::precompiles;
use lean_sphincs::v160::{self as native, Signature, key_gen, sign, verify};
use reference_sphincs_v160 as upstream;
use secp256k1::{Message, SecretKey, ecdsa::RecoverableSignature};
use std::sync::OnceLock;

const KNOWN_ANSWER: &str = include_str!("../../crates/sphincs/tests/vectors/v160/known_answer.hex");

struct Case {
    seed: B256,
    message: native::Message,
    public_key: native::PublicKey,
    signature: Signature,
    reference_key: reference::PublicKey,
    reference_signature: reference::ParsedSignature,
}

struct Fixtures {
    cases: Vec<Case>,
    late_reject: Signature,
    ec_message: B256,
    ec_signature: [u8; 64],
    ec_recovery_id: u8,
}

fn fixtures() -> &'static Fixtures {
    static FIXTURES: OnceLock<Fixtures> = OnceLock::new();
    FIXTURES.get_or_init(|| {
        let cases: Vec<_> = reference::fixtures()
            .into_iter()
            .map(|(seed, message, expected)| {
                let public_key = key_gen(&seed);
                let signature = sign(&seed, &message).unwrap();
                assert_eq!(signature, expected);
                assert_eq!(reference::key_gen(&seed), public_key);
                assert_eq!(reference::sign(&seed, &message), expected);
                assert!(reference::verify(
                    &public_key,
                    &message,
                    signature.as_slice()
                ));
                let reference_key = reference::PublicKey::from_bytes(&public_key.0);
                let reference_signature = reference::ParsedSignature::from_bytes(&signature.0);
                assert!(verify(&public_key, &message, signature.as_slice()));
                Case {
                    seed,
                    message,
                    public_key,
                    signature,
                    reference_key,
                    reference_signature,
                }
            })
            .collect();
        assert_eq!(cases.len(), 3);
        let mut late_reject = cases[0].signature;
        *late_reject.last_mut().unwrap() ^= 1;
        assert!(!verify(
            &cases[0].public_key,
            &cases[0].message,
            late_reject.as_slice()
        ));
        assert!(!reference::verify(
            &cases[0].public_key,
            &cases[0].message,
            late_reject.as_slice(),
        ));
        let ec_message = B256::repeat_byte(42);
        let secret = SecretKey::from_secret_bytes([1; 32]).unwrap();
        let signature = RecoverableSignature::sign_ecdsa_recoverable(
            Message::from_digest(ec_message.0),
            &secret,
        );
        let (ec_recovery_id, ec_signature) = signature.serialize_compact();
        assert!(
            precompiles::crypto()
                .secp256k1_ecrecover(&ec_signature, ec_recovery_id.to_u8(), &ec_message.0)
                .is_ok()
        );
        Fixtures {
            cases,
            late_reject,
            ec_message,
            ec_signature,
            ec_recovery_id: ec_recovery_id.to_u8(),
        }
    })
}

fn main() {
    // Fixture parsing, signing and correctness checks stay outside every measurement.
    let _ = fixtures();
    divan::main();
}
