//! Additional ML-DSA comparisons against AWS-LC.
use super::{B256, Suite, Wire, verify_ml, verify_ml_reference};
use alloy_primitives::keccak256_uncached;
use aws_lc_rs::signature::{
    KeyPair, ML_DSA_65, PqdsaKeyPair, PqdsaSigningAlgorithm, PqdsaVerificationAlgorithm,
    UnparsedPublicKey,
};
use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
use lean_crypto::ml_dsa::{MlDsa65, MlDsaParams, SigningKey};
use std::hint::black_box;

pub(super) fn register<P: MlDsaParams + 'static>(
    suite: &mut Suite,
    name: &str,
    signing: &'static PqdsaSigningAlgorithm,
    verifying: &'static PqdsaVerificationAlgorithm,
    wire: &Wire,
) {
    let aws = suite.keygen(name, "AWS-LC", move |seed, _| {
        PqdsaKeyPair::from_seed(signing, seed.as_slice()).unwrap()
    });
    let messages = suite.inputs.map(|(_, msg)| msg);
    suite.verification(
        format!("{name}/verify/AWS-LC"),
        wire,
        messages,
        move |pk, msg, sig| {
            UnparsedPublicKey::new(verifying, pk)
                .verify(msg.as_slice(), sig)
                .is_ok()
        },
    );

    // AWS-LC randomizes signatures. Compare its caller-buffer API with the
    // native hedged signer and cross-verify instead of comparing signature bytes.
    let native = suite
        .inputs
        .map(|(seed, _)| SigningKey::<P>::from_seed(&seed.0));
    let mut rng = ChaCha20Rng::from_seed([42; 32]);
    let mut ours = vec![0; signing.signature_len()];
    let mut theirs = vec![0; signing.signature_len()];
    for (i, msg) in messages.iter().enumerate() {
        let pk = aws[i].public_key().as_ref();
        assert_eq!(pk, wire[i].0, "{name} AWS-LC public key mismatch");
        native[i]
            .sign_randomized_into(msg.as_slice(), &[], &mut rng, &mut ours)
            .unwrap();
        let len = aws[i].sign(msg.as_slice(), &mut theirs).unwrap();
        assert_eq!(len, theirs.len());
        let verifier = UnparsedPublicKey::new(verifying, pk);
        verifier.verify(msg.as_slice(), &ours).unwrap();
        assert!(verify_ml::<P, _>(pk, msg, &theirs));
        let mut wrong = *msg;
        wrong[0] ^= 1;
        assert!(verifier.verify(wrong.as_slice(), &ours).is_err());
        assert!(!verify_ml::<P, _>(pk, &wrong, &theirs));
    }
    let count = messages.len() as u64;
    suite.add(
        format!("{name}/sign-randomized-into/native"),
        count,
        move || {
            for (key, msg) in native.iter().zip(&messages) {
                black_box(key)
                    .sign_randomized_into(black_box(msg.as_slice()), &[], &mut rng, &mut ours)
                    .unwrap();
                black_box(&ours[..]);
            }
        },
    );
    suite.add(
        format!("{name}/sign-randomized-into/AWS-LC"),
        count,
        move || {
            for (key, msg) in aws.iter().zip(&messages) {
                let len = black_box(key)
                    .sign(black_box(msg.as_slice()), &mut theirs)
                    .unwrap();
                black_box(&theirs[..len]);
            }
        },
    );
    eprintln!("{name}: AWS-LC keygen, randomized cross-signing and wire verification passed");
}

fn verify_tempo(pk: &[u8], digest: &B256, sig: &[u8]) -> bool {
    // Tempo wraps the raw key in SubjectPublicKeyInfo before AWS-LC's DER-first parser.
    const SPKI_PREFIX: &[u8] =
        &alloy_primitives::hex!("308207b2300b0609608648016503040312038207a100");
    if pk.len() != 1952 || sig.len() != 3309 {
        return false;
    }
    let spki = [SPKI_PREFIX, pk].concat();
    UnparsedPublicKey::new(&ML_DSA_65, spki)
        .verify(digest.as_slice(), sig)
        .is_ok()
}

pub(super) fn tempo(suite: &mut Suite) {
    let digests = suite.inputs.map(|(_, msg)| keccak256_uncached(msg));
    let wire: Wire = suite
        .inputs
        .iter()
        .zip(digests)
        .map(|((seed, _), digest)| {
            let key = SigningKey::<MlDsa65>::from_seed(&seed.0);
            let sig = key.sign_with_context(digest.as_slice(), &[]).unwrap();
            (key.verifying_key_ref().as_ref().to_vec(), sig.to_vec())
        })
        .collect();
    let (pk, sig) = &wire[0];
    assert!(!verify_tempo(&pk[1..], &digests[0], sig));
    assert!(!verify_tempo(pk, &digests[0], &sig[1..]));
    let name = "ML-DSA-65/verify-tempo-32";
    suite.verification(
        format!("{name}/native"),
        &wire,
        digests,
        verify_ml::<MlDsa65, _>,
    );
    suite.verification(
        format!("{name}/RustCrypto"),
        &wire,
        digests,
        verify_ml_reference::<ml_dsa_reference::MlDsa65, _>,
    );
    suite.verification(format!("{name}/AWS-LC"), &wire, digests, verify_tempo);
    eprintln!("{name}: native, RustCrypto and AWS-LC passed");
}
