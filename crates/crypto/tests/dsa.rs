//! Pure-mode interoperability and the shared signing traits.

#![cfg(feature = "ml-dsa")]

use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
use lean_crypto::{Scheme, Signer, Verifier};

fn check_signer(key: &impl Signer<Message = [u8]>, scheme: Scheme, pk_len: usize, sig_len: usize) {
    let public = key.verifying_key();
    let message = [0x11; 32];
    let signature = key.sign(&message).unwrap();
    let bytes = signature.as_ref();
    assert_eq!(key.scheme(), scheme);
    assert_eq!(public.scheme(), scheme);
    assert_eq!(public.as_ref().len(), pk_len);
    assert_eq!(bytes.len(), sig_len);
    assert!(public.verify(&message, bytes));
    assert!(!public.verify(&[0x12; 32], bytes));
    assert!(!public.verify(&message, &bytes[1..]));
}

mod ml_dsa {
    use super::*;
    use lean_crypto::ml_dsa::{MlDsa44, MlDsa65, MlDsaParams, SigningKey, VerifyingKey};

    const ML44: &[u8] = include_bytes!("vectors/ml-dsa-44.bin");
    const ML65: &[u8] = include_bytes!("vectors/ml-dsa-65.bin");

    fn check_vector<P: MlDsaParams>(
        wrong: &VerifyingKey<P>,
        vector: &[u8],
        pk_len: usize,
        sig_len: usize,
        ctx_len: usize,
    ) {
        let (pk, rest) = vector.split_at(pk_len);
        let (signature, rest) = rest.split_at(sig_len);
        let (context, message) = rest.split_at(ctx_len);
        let public = VerifyingKey::<P>::try_from(pk).unwrap();
        assert_eq!(public.as_ref(), pk);
        assert!(public.verify_with_context(message, context, signature));
        assert!(!public.verify_with_context(message, b"", signature));
        assert!(!wrong.verify_with_context(message, context, signature));
        let mut malformed = signature.to_vec();
        malformed[sig_len - 1] = 0xff; // Impossible hint count.
        assert!(!public.verify_with_context(message, context, &malformed));
    }

    #[test]
    fn ml_dsa_44() {
        let key = SigningKey::<MlDsa44>::from_seed(&[7; 32]);
        check_signer(&key, Scheme::MlDsa44, 1312, 2420);
        let public = key.verifying_key();
        check_vector(&public, ML44, 1312, 2420, 255);
        assert!(VerifyingKey::<MlDsa44>::try_from(&ML65[..1952]).is_err());
        assert!(!public.verify(b"message", &ML65[1952..1952 + 3309]));
    }

    #[test]
    fn ml_dsa_65() {
        let key = SigningKey::<MlDsa65>::from_seed(&[7; 32]);
        check_signer(&key, Scheme::MlDsa65, 1952, 3309);
        let public = key.verifying_key();
        check_vector(&public, ML65, 1952, 3309, 217);
        assert!(VerifyingKey::<MlDsa65>::try_from(&ML44[..1312]).is_err());
        assert!(!public.verify(b"message", &ML44[1312..1312 + 2420]));
    }

    #[test]
    fn raw_key_with_der_prefix() {
        let (pk, signature) = include_bytes!("vectors/ml-dsa-65-der-prefix.bin").split_at(1952);
        let public = VerifyingKey::<MlDsa65>::try_from(pk).unwrap();
        assert!(public.verify(&[0x44; 32], signature));
    }

    #[test]
    fn signing_context_and_randomness() {
        let key = SigningKey::<MlDsa44>::from_seed(&[9; 32]);
        let public = key.verifying_key();
        let mut rng = ChaCha20Rng::from_seed([3; 32]);
        let context = [1; 255];
        let sig = key.sign_randomized(b"message", &context, &mut rng).unwrap();
        assert!(public.verify_with_context(b"message", &context, &sig));
        assert!(key.sign_with_context(b"message", &[1; 256]).is_err());
        assert!(!public.verify_with_context(b"message", &[1; 256], &sig));
    }
}
