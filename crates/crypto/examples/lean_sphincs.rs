//! Sign a 36-byte message and check that changing it invalidates the signature.

use lean_crypto::{
    Scheme, Signer, Verifier,
    sphincs::{B256, Message, SignError, SigningKey},
};

fn main() -> Result<(), SignError> {
    // This public seed is for the example only. Use a uniformly random secret seed in production.
    let seed = B256::repeat_byte(0x42);
    let signer = SigningKey::from_seed(&seed);
    let message = Message::new(*b"leanSPHINCS demo: approve transfer 1");
    let signature = signer.sign(&message)?;

    let key = signer.verifying_key();
    assert_eq!(key.scheme(), Scheme::LeanSphincs);
    assert!(key.verify(&message, signature.as_ref()));

    let changed = Message::new(*b"leanSPHINCS demo: approve transfer 2");
    assert!(!key.verify(&changed, signature.as_ref()));
    println!("Signature verified for the original message and rejected for the changed message.");
    Ok(())
}
