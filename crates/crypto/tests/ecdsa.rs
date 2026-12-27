//! Exercise both directions across the shared and standalone message APIs.

#![cfg(any(feature = "p384", feature = "p521"))]

use chacha20::{ChaCha20Rng, rand_core::SeedableRng};
use lean_crypto::{Scheme, Signer, Verifier, ecdsa::RandomizedSigner};

macro_rules! interop {
    ($curve:ident, $scheme:ident) => {
        #[test]
        fn $curve() {
            use lean_ecdsa::$curve as curve;
            let key = curve::key_gen(&mut ChaCha20Rng::from_seed([1; 32]));
            let mut rng = ChaCha20Rng::from_seed([2; 32]);
            let mut reference = ChaCha20Rng::from_seed([2; 32]);
            let signer = RandomizedSigner::new(&key, &mut rng);
            let public = signer.verifying_key();
            let compressed = key.verifying_key().to_sec1_point(true);
            assert_eq!(signer.scheme(), Scheme::$scheme);
            assert_eq!(public.scheme(), signer.scheme());
            assert_eq!(public.as_ref().len(), curve::PUBLIC_KEY_BYTES);

            for message in [b"".as_slice(), b"shared ECDSA"] {
                let signed = signer.sign(message).unwrap();
                let raw = curve::sign(&key, message, &mut reference).unwrap();
                assert_eq!(signed.as_ref(), raw.as_ref());
                // Compare deterministic public bytes across separate Cargo feature builds.
                println!(
                    "facade-bytes {:02x?} {:02x?}",
                    public.as_ref(),
                    signed.as_ref()
                );
                assert!(curve::verify(public.as_ref(), message, signed.as_ref()));
                assert!(compressed.verify(message, raw.as_ref()));
                assert!(!public.verify(message, &raw.as_ref()[1..]));
            }
        }
    };
}

#[cfg(feature = "p384")]
interop!(p384, EcdsaP384);
#[cfg(feature = "p521")]
interop!(p521, EcdsaP521);
