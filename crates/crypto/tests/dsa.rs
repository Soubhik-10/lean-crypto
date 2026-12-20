//! Pure-mode interoperability and the shared signing traits.

#![cfg(any(feature = "ml-dsa", feature = "slh-dsa"))]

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

#[cfg(feature = "ml-dsa")]
mod ml_dsa {
    use super::*;
    use lean_crypto::ml_dsa::{MlDsa44, MlDsa65, MlDsaParams, SigningKey, VerifyingKey};

    const ML44: &[u8] = include_bytes!("vectors/ml-dsa-44.bin");
    const ML65: &[u8] = include_bytes!("vectors/ml-dsa-65.bin");

    fn check_vector<P: MlDsaParams>(
        signer: &SigningKey<P>,
        vector: &[u8],
        pk_len: usize,
        sig_len: usize,
        ctx_len: usize,
        hints: (usize, usize),
    ) {
        let (pk, rest) = vector.split_at(pk_len);
        let (signature, rest) = rest.split_at(sig_len);
        let (context, message) = rest.split_at(ctx_len);
        let borrowed = signer.verifying_key_ref();
        assert_eq!(borrowed.as_ref(), signer.verifying_key().as_ref());
        let signed = signer.sign_with_context(message, context).unwrap();
        assert!(borrowed.verify_with_context(message, context, &signed));
        assert!(!borrowed.verify_with_context(message, context, signature));

        let public = VerifyingKey::<P>::try_from(pk).unwrap();
        assert_eq!(public.as_ref(), pk);
        assert!(public.verify_with_context(message, context, signature));
        assert!(!public.verify_with_context(message, b"", signature));
        let mut malformed = signature.to_vec();
        malformed[sig_len - 1] = 0xff; // Impossible hint count.
        assert!(!public.verify_with_context(message, context, &malformed));

        let (rows, capacity) = hints;
        let positions = sig_len - rows - capacity;
        let used = usize::from(signature[sig_len - 1]);
        assert!(used < capacity && signature[sig_len - rows] >= 2);

        malformed.copy_from_slice(signature);
        malformed[sig_len - rows + 1] = 0; // Decreasing cumulative count.
        assert!(!public.verify_with_context(message, context, &malformed));
        malformed.copy_from_slice(signature);
        malformed[positions - 3..positions].fill(0); // Last response coefficient equals gamma1.
        assert!(!public.verify_with_context(message, context, &malformed));

        // Both mutations preserve the set of hints for a permissive parser.
        malformed.copy_from_slice(signature);
        malformed[positions + used] = 1;
        assert!(!public.verify_with_context(message, context, &malformed));
        malformed.copy_from_slice(signature);
        malformed.swap(positions, positions + 1);
        assert!(!public.verify_with_context(message, context, &malformed));
    }

    #[test]
    fn ml_dsa_44() {
        let key = SigningKey::<MlDsa44>::from_seed(&[7; 32]);
        check_signer(&key, Scheme::MlDsa44, 1312, 2420);
        let public = key.verifying_key_ref();
        check_vector(&key, ML44, 1312, 2420, 255, (4, 80));
        assert!(VerifyingKey::<MlDsa44>::try_from(&ML65[..1952]).is_err());
        assert!(!public.verify(b"message", &ML65[1952..1952 + 3309]));
    }

    #[test]
    fn ml_dsa_65() {
        let key = SigningKey::<MlDsa65>::from_seed(&[7; 32]);
        check_signer(&key, Scheme::MlDsa65, 1952, 3309);
        let public = key.verifying_key_ref();
        check_vector(&key, ML65, 1952, 3309, 217, (6, 55));
        assert!(VerifyingKey::<MlDsa65>::try_from(&ML44[..1312]).is_err());
        assert!(!public.verify(b"message", &ML44[1312..1312 + 2420]));
    }

    fn check_seeded_signing<P: MlDsaParams>(fixture: &[u8], pk_len: usize) {
        let (seed, rest) = fixture.split_at(32);
        let (public, signature) = rest.split_at(pk_len);
        let key = SigningKey::<P>::from_seed(seed.try_into().unwrap());
        assert_eq!(key.verifying_key().as_ref(), public);
        let message = b"lean-crypto seeded signature fixture";
        let context = b"baseline";
        let actual = key.sign_with_context(message, context).unwrap();
        assert_eq!(actual.as_slice(), signature);
        let imported = VerifyingKey::<P>::try_from(public).unwrap();
        assert!(imported.verify_with_context(message, context, signature));
    }

    #[test]
    fn seeded_key_generation_and_signatures() {
        check_seeded_signing::<MlDsa44>(include_bytes!("vectors/ml-dsa-44-signing.bin"), 1312);
        check_seeded_signing::<MlDsa65>(include_bytes!("vectors/ml-dsa-65-signing.bin"), 1952);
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
        assert!(
            key.sign_randomized(b"message", &[1; 256], &mut rng)
                .is_err()
        );
        assert_eq!(rng.get_word_pos(), 0);
        let context = [1; 255];
        let sig = key.sign_randomized(b"message", &context, &mut rng).unwrap();
        assert!(public.verify_with_context(b"message", &context, &sig));
        assert!(key.sign_with_context(b"message", &[1; 256]).is_err());
        assert!(!public.verify_with_context(b"message", &[1; 256], &sig));
    }
}

#[cfg(feature = "slh-dsa")]
mod slh_dsa {
    use super::*;
    use lean_crypto::slh_dsa::{
        Shake128s, Shake256f, Shake256s, SigningKey, SlhDsaParams, VerifyingKey,
    };

    const SHAKE256S: &[u8] = include_bytes!("vectors/shake256s.bin");
    const SHAKE256F: &[u8] = include_bytes!("vectors/shake256f.bin");

    fn check_vector<P: SlhDsaParams>(
        wrong: &VerifyingKey<P>,
        vector: &[u8],
        sig_len: usize,
        ctx_len: usize,
    ) {
        let (sk, rest) = vector.split_at(2 * wrong.as_ref().len());
        let (signature, rest) = rest.split_at(sig_len);
        let (context, message) = rest.split_at(ctx_len);
        let key = SigningKey::<P>::try_from(sk).unwrap();
        let actual = key.sign_with_context(message, context).unwrap();
        assert_eq!(actual.as_ref(), signature);
        let public = VerifyingKey::<P>::try_from(&sk[sk.len() / 2..]).unwrap();
        assert!(public.verify_with_context(message, context, signature));
        assert!(!public.verify_with_context(message, b"other", signature));
        assert!(!wrong.verify_with_context(message, context, signature));
        let mut altered = signature.to_vec();
        altered[0] ^= 1;
        assert!(!public.verify_with_context(message, context, &altered));
    }

    #[test]
    fn shake_128s() {
        let mut rng = ChaCha20Rng::from_seed([7; 32]);
        let key = SigningKey::<Shake128s>::new(&mut rng);
        check_signer(&key, Scheme::SlhDsaShake128s, 32, 7856);
        let public = key.verifying_key();
        check_vector(&public, include_bytes!("vectors/shake128s.bin"), 7856, 0);
        for other in [SHAKE256S, SHAKE256F] {
            assert!(VerifyingKey::<Shake128s>::try_from(&other[64..128]).is_err());
        }
        assert!(!public.verify(b"message", &SHAKE256S[128..128 + 29792]));
        assert!(!public.verify(b"message", &SHAKE256F[128..128 + 49856]));
    }

    #[test]
    fn tempo_digest_is_a_pure_message() {
        let (pk, signatures) = include_bytes!("vectors/shake128s-tempo.bin").split_at(32);
        let (pure, prehashed) = signatures.split_at(7856);
        let public = VerifyingKey::<Shake128s>::try_from(pk).unwrap();
        let digest = [0x11; 32];
        assert!(public.verify(&digest, pure));
        assert!(!public.verify(&digest, prehashed));
    }

    #[test]
    fn shake_256f() {
        let mut rng = ChaCha20Rng::from_seed([7; 32]);
        let key = SigningKey::<Shake256f>::new(&mut rng);
        check_signer(&key, Scheme::SlhDsaShake256f, 64, 49856);
        let public = key.verifying_key();
        check_vector(&public, SHAKE256F, 49856, 6);
        assert!(!public.verify(b"message", &SHAKE256S[128..128 + 29792]));
        let sig = key.sign_randomized(b"message", b"ctx", &mut rng).unwrap();
        assert!(public.verify_with_context(b"message", b"ctx", sig.as_ref()));
    }

    #[test]
    fn shake_256s() {
        let mut rng = ChaCha20Rng::from_seed([7; 32]);
        let key = SigningKey::<Shake256s>::new(&mut rng);
        check_signer(&key, Scheme::SlhDsaShake256s, 64, 29792);
        let public = key.verifying_key();
        check_vector(&public, SHAKE256S, 29792, 255);
        assert!(!public.verify(b"message", &SHAKE256F[128..128 + 49856]));
        assert!(key.sign_with_context(b"message", &[0; 256]).is_err());
        assert!(!public.verify_with_context(b"message", &[0; 256], &SHAKE256S[128..128 + 29792]));
    }
}
