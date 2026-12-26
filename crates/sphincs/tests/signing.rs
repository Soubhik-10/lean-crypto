//! Pinned signing/key-generation vectors and deterministic round trips.

mod common;

use lean_sphincs::{B256, SignError, key_gen, sign, verify};

#[test]
fn signing_matches_pinned_bytes_and_binds_seed_and_message() {
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let (public_key, message, expected) = common::known_answer();
    assert_eq!(key_gen(&seed), public_key);
    let signature = sign(&seed, &message).unwrap();
    assert_eq!(signature.as_slice(), expected);
    assert_eq!(sign(&seed, &message).unwrap(), signature);
    assert!(verify(&public_key, &message, signature.as_slice()));
    let mut other_message = message;
    other_message[35] ^= 1;
    assert!(!verify(&public_key, &other_message, signature.as_slice()));
    let mut other_seed = seed;
    other_seed[31] ^= 1;
    let other_key = key_gen(&other_seed);
    assert_ne!(other_key, public_key);
    assert!(!verify(&other_key, &message, signature.as_slice()));
}

#[test]
fn search_errors_identify_the_exhausted_budget() {
    assert_eq!(
        SignError::RandomizerExhausted.to_string(),
        "no randomizer selects a kept top-tree leaf"
    );
    assert_eq!(
        SignError::CounterExhausted { layer: 2 }.to_string(),
        "no admissible WOTS+C counter for layer 2"
    );
}
