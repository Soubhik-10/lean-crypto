//! RFC 6979 A.2.6 verification and the message/prehash API contract.

#![cfg(feature = "p384")]

use hex_literal::hex;
use lean_ecdsa::p384;
use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use sha2::{Digest, Sha384};

#[test]
fn published_vector_and_randomized_signing_preserve_the_message_contract() {
    // https://www.rfc-editor.org/rfc/rfc6979#appendix-A.2.6
    let secret = hex!(
        "6b9d3dad2e1b8c1c05b19875b6659f4de23c3b667bf297ba9aa47740787137d8
         96d5724e4c70a825f872c9ea60d2edf5"
    );
    let public_key = hex!(
        "04
         ec3a4e415b4e19a4568618029f427fa5da9a8bc4ae92e02e06aae5286b300c64
         def8f0ea9055866064a254515480bc13
         8015d9b72d7d57244ea8ef9ac0c621896708a59367f9dfb9f54ca84b3f1c9db1
         288b231c3ae0d4fe7344fd2533264720"
    );
    let expected = hex!(
        "94edbb92a5ecb8aad4736e56c691916b3f88140666ce9fa73d64c4ea95ad133c
         81a648152e44acf96e36dd1e80fabe46
         99ef4aeb15f178cea1fe40db2603138f130e740a19624526203b6351d0a3a94f
         a329c145786e679e7b82c71a38628ac8"
    );
    let message = b"sample";
    let digest: [u8; p384::DIGEST_BYTES] = Sha384::digest(message).into();
    let key = p384::SigningKey::from_slice(&secret).unwrap();
    assert_eq!(&key.to_bytes()[..], secret);
    assert_eq!(
        key.verifying_key().to_sec1_point(false).as_bytes(),
        public_key
    );
    let compressed = key.verifying_key().to_sec1_point(true);
    for encoded in [public_key.as_slice(), compressed.as_bytes()] {
        assert!(p384::verify(encoded, message, &expected));
        assert!(p384::verify_prehash(encoded, &digest, &expected));
    }

    let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
    let mut prehash_rng = rng.clone();
    let signature = p384::sign(&key, message, &mut rng).unwrap();
    let prehash_signature = p384::sign_prehash(&key, &digest, &mut prehash_rng).unwrap();
    assert_eq!(signature, prehash_signature);
    assert_eq!(signature.to_bytes().len(), p384::SIGNATURE_BYTES);
    assert!(p384::verify(&public_key, message, &signature.to_bytes()));
    assert!(p384::verify_prehash(
        &public_key,
        &digest,
        &signature.to_bytes()
    ));
    assert!(!p384::verify(&public_key, &digest, &signature.to_bytes()));
    let twice: [u8; p384::DIGEST_BYTES] = Sha384::digest(digest).into();
    assert!(!p384::verify_prehash(
        &public_key,
        &twice,
        &signature.to_bytes()
    ));

    let other_key = p384::key_gen(&mut rng);
    assert!(!p384::verify(
        other_key.verifying_key().to_sec1_point(false).as_bytes(),
        message,
        &expected
    ));
    assert!(!p384::verify(&public_key, b"Sample", &expected));
    let mut changed = expected;
    changed[48] ^= 1;
    assert!(!p384::verify(&public_key, message, &changed));
    let mut invalid_key = [0; p384::PUBLIC_KEY_BYTES];
    invalid_key[0] = 4;
    assert!(!p384::verify(&invalid_key, message, &expected));
    assert!(!p384::verify(&public_key[..96], message, &expected));
    for invalid in [[0; p384::SIGNATURE_BYTES], [0xff; p384::SIGNATURE_BYTES]] {
        assert!(!p384::verify(&public_key, message, &invalid));
        assert!(!p384::verify_prehash(&public_key, &digest, &invalid));
    }
    assert!(!p384::verify(&public_key, message, &expected[..95]));
    let mut extended = expected.to_vec();
    extended.push(0);
    assert!(!p384::verify(&public_key, message, &extended));
    let der = p384_reference::ecdsa::Signature::from_slice(&expected)
        .unwrap()
        .to_der();
    assert!(!p384::verify(&public_key, message, der.as_bytes()));
    assert!(p384::SigningKey::from_slice(&[0; p384::SECRET_KEY_BYTES]).is_err());
    assert!(p384::SigningKey::from_slice(&[0xff; p384::SECRET_KEY_BYTES]).is_err());
}
