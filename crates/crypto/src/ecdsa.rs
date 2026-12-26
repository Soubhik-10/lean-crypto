//! Message signing with an explicit caller-provided cryptographic RNG.

use crate::{Scheme, Signer, Verifier};
use core::{cell::RefCell, fmt};
#[cfg(feature = "p384")]
pub use lean_ecdsa::p384;
#[cfg(feature = "p521")]
pub use lean_ecdsa::p521;
pub use lean_ecdsa::{Error, rand_core::CryptoRng};

/// Borrows a curve signing key and its randomness source for the shared signing API.
pub struct RandomizedSigner<'a, K, R> {
    key: &'a K,
    rng: RefCell<&'a mut R>,
}

impl<K, R> fmt::Debug for RandomizedSigner<'_, K, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RandomizedSigner").finish_non_exhaustive()
    }
}

impl<'a, K, R: CryptoRng> RandomizedSigner<'a, K, R> {
    /// Use this RNG for each signature. The key and RNG stay with the caller.
    pub const fn new(key: &'a K, rng: &'a mut R) -> Self {
        Self {
            key,
            rng: RefCell::new(rng),
        }
    }
}

macro_rules! impl_ecdsa {
    ($curve:ident, $scheme:ident) => {
        impl<R: CryptoRng> Signer for RandomizedSigner<'_, $curve::SigningKey, R> {
            type Message = [u8];
            type Signature = $curve::Signature;
            type VerifyingKey = $curve::EncodedPoint;
            type Error = Error;

            fn scheme(&self) -> Scheme {
                Scheme::$scheme
            }

            fn verifying_key(&self) -> Self::VerifyingKey {
                self.key.verifying_key().to_sec1_point(false)
            }

            fn sign(&self, message: &[u8]) -> Result<Self::Signature, Error> {
                let mut rng = self.rng.try_borrow_mut().map_err(|_| Error::new())?;
                $curve::sign(self.key, message, &mut **rng)
            }
        }

        impl Verifier for $curve::EncodedPoint {
            type Message = [u8];

            fn scheme(&self) -> Scheme {
                Scheme::$scheme
            }

            fn verify(&self, message: &[u8], signature: &[u8]) -> bool {
                $curve::verify(self.as_bytes(), message, signature)
            }
        }
    };
}

#[cfg(feature = "p384")]
impl_ecdsa!(p384, EcdsaP384);
#[cfg(feature = "p521")]
impl_ecdsa!(p521, EcdsaP521);
