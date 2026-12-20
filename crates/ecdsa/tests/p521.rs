//! P-521/SHA-512 interoperability and encoding checks.

#![cfg(feature = "p521")]

use hex_literal::hex;
use lean_ecdsa::p521::{self, SigningKey, VerifyingKey};
use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use sha2::{Digest, Sha512};

#[test]
fn published_vector_and_signing_preserve_hashing_and_leading_zeroes() {
    // NIST FIPS 186-4 SigGen, P-521/SHA-512, first case as published in
    // RustCrypto p521/v0.13.3, src/test_vectors/ecdsa.rs, commit
    // 24e3306c1aea26ab1b1a565efca066574059ca18. Its m has two field-width
    // padding bytes before this 64-byte SHA-512 digest.
    let digest = hex!(
        "65f83408092261bda599389df03382c5be01a81fe00a36f3f4bb6541263f801627c440e50809712b0cace7c217e6e5051af81de9bfec3204dcd63c4f9a741047"
    );
    let secret = hex!(
        "00f749d32704bc533ca82cef0acf103d8f4fba67f08d2678e515ed7db886267ffaf02fab0080dca2359b72f574ccc29a0f218c8655c0cccf9fee6c5e567aa14cb926"
    );
    let x = hex!(
        "0061387fd6b95914e885f912edfbb5fb274655027f216c4091ca83e19336740fd81aedfe047f51b42bdf68161121013e0d55b117a14e4303f926c8debb77a7fdaad1"
    );
    let y = hex!(
        "00e7d0c75c38626e895ca21526b9f9fdf84dcecb93f2b233390550d2b1463b7ee3f58df7346435ff0434199583c97c665a97f12f706f2357da4b40288def888e59e6"
    );
    let expected = hex!(
        "004de826ea704ad10bc0f7538af8a3843f284f55c8b946af9235af5af74f2b76e099e4bc72fd79d28a380f8d4b4c919ac290d248c37983ba05aea42e2dd79fdd33e8
         0087488c859a96fea266ea13bf6d114c429b163be97a57559086edb64aed4a18594b46fb9efc7fd25d8b2de8f09ca0587f54bd287299f47b2ff124aac566e8ee3b43"
    );
    let mut public_key = [0; p521::PUBLIC_KEY_BYTES];
    public_key[0] = 4;
    public_key[1..67].copy_from_slice(&x);
    public_key[67..].copy_from_slice(&y);
    let key = SigningKey::from_slice(&secret).unwrap();
    let verifying_key = VerifyingKey::from(&key);
    assert_eq!(&key.to_bytes()[..], secret);
    assert_eq!(verifying_key.to_sec1_point(false).as_bytes(), public_key);
    assert_eq!(expected.len(), p521::SIGNATURE_BYTES);
    assert!(p521::verify_prehash(&public_key, &digest, &expected));
    let compressed = verifying_key.to_sec1_point(true);
    assert!(p521::verify_prehash(
        compressed.as_bytes(),
        &digest,
        &expected
    ));
    assert!(!p521::verify(&public_key, &digest, &expected));

    let message = b"P-521 signing interface";
    let prehash: [u8; p521::DIGEST_BYTES] = Sha512::digest(message).into();
    let mut rng = ChaCha20Rng::from_seed([7; 32]);
    let mut prehash_rng = rng.clone();
    let signed = p521::sign(&key, message, &mut rng).unwrap();
    let prehashed = p521::sign_prehash(&key, &prehash, &mut prehash_rng).unwrap();
    assert_eq!(signed, prehashed);
    assert!(p521::verify(&public_key, message, &signed.to_bytes()));
    assert!(p521::verify_prehash(
        &public_key,
        &prehash,
        &signed.to_bytes()
    ));
    let hashed_twice: [u8; p521::DIGEST_BYTES] = Sha512::digest(prehash).into();
    assert!(!p521::verify_prehash(
        &public_key,
        &hashed_twice,
        &signed.to_bytes()
    ));
    assert!(!p521::verify(
        &public_key,
        b"changed message",
        &signed.to_bytes()
    ));
    let other = p521::key_gen(&mut rng);
    let other_key = VerifyingKey::from(&other).to_sec1_point(false);
    assert!(!p521::verify(
        other_key.as_bytes(),
        message,
        &signed.to_bytes()
    ));

    for length in [0, 1, 65, 66, 131] {
        assert!(!p521::verify_prehash(
            &public_key,
            &digest,
            &expected[..length]
        ));
    }
    let mut extended = [0; p521::SIGNATURE_BYTES + 1];
    extended[..p521::SIGNATURE_BYTES].copy_from_slice(&expected);
    assert!(!p521::verify_prehash(&public_key, &digest, &extended));
    let parsed = p521_reference::ecdsa::Signature::from_slice(&expected).unwrap();
    assert!(!p521::verify_prehash(
        &public_key,
        &digest,
        parsed.to_der().as_bytes()
    ));
    for offset in [0, 65, 66, 131] {
        let mut changed = expected;
        changed[offset] ^= 1;
        assert!(!p521::verify_prehash(&public_key, &digest, &changed));
    }
    let mut zero_r = expected;
    zero_r[..66].fill(0);
    let mut zero_s = expected;
    zero_s[66..].fill(0);
    for invalid in [zero_r, zero_s, [0xff; p521::SIGNATURE_BYTES]] {
        assert!(!p521::verify_prehash(&public_key, &digest, &invalid));
    }
    for invalid in [&[0][..], &public_key[1..], &[0; p521::PUBLIC_KEY_BYTES][..]] {
        assert!(!p521::verify_prehash(invalid, &digest, &expected));
    }
    assert!(SigningKey::from_slice(&[0; p521::SECRET_KEY_BYTES]).is_err());
    assert!(SigningKey::from_slice(&[0xff; p521::SECRET_KEY_BYTES]).is_err());
}
