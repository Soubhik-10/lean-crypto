#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

pub use ml_dsa::{
    EncodedSignature as Signature, Error, MlDsa44, MlDsa65, MlDsaParams, signature::rand_core,
};
use ml_dsa::{EncodedVerifyingKey, Keypair};

/// An expanded signing key. Reuse it across messages.
#[derive(Debug)]
pub struct SigningKey<P: MlDsaParams>(ml_dsa::SigningKey<P>);

impl<P: MlDsaParams> SigningKey<P> {
    /// Generate a key pair from a uniformly random, secret 32-byte seed.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        Self(ml_dsa::SigningKey::from_seed(seed.into()))
    }

    /// Prepare the public key for repeated verification.
    pub fn verifying_key(&self) -> VerifyingKey<P> {
        let key = self.0.verifying_key();
        VerifyingKey {
            encoded: key.encode(),
            key,
        }
    }

    /// Deterministic pure ML-DSA. Contexts longer than 255 bytes are rejected.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature<P>, Error> {
        Ok(self
            .0
            .expanded_key()
            .sign_deterministic(message, context)?
            .encode())
    }

    /// Hedged pure ML-DSA with fresh randomness. RNG failure returns an error.
    pub fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
    ) -> Result<Signature<P>, Error> {
        Ok(self
            .0
            .expanded_key()
            .sign_randomized(message, context, rng)?
            .encode())
    }
}

/// A decoded verification key with its raw FIPS 204 encoding.
#[derive(Debug)]
pub struct VerifyingKey<P: MlDsaParams> {
    encoded: EncodedVerifyingKey<P>,
    key: ml_dsa::VerifyingKey<P>,
}

impl<P: MlDsaParams> TryFrom<&[u8]> for VerifyingKey<P> {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        let encoded = EncodedVerifyingKey::<P>::try_from(bytes).map_err(|_| Error::new())?;
        Ok(Self {
            key: ml_dsa::VerifyingKey::decode(&encoded),
            encoded,
        })
    }
}

impl<P: MlDsaParams> AsRef<[u8]> for VerifyingKey<P> {
    fn as_ref(&self) -> &[u8] {
        &self.encoded
    }
}

impl<P: MlDsaParams> VerifyingKey<P> {
    /// Check a pure ML-DSA signature. Malformed encodings and invalid contexts fail closed.
    pub fn verify_with_context(&self, message: &[u8], context: &[u8], signature: &[u8]) -> bool {
        let Ok(encoded) = <&Signature<P>>::try_from(signature) else {
            return false;
        };
        ml_dsa::Signature::<P>::decode(encoded)
            .is_some_and(|sig| self.key.verify_with_context(message, context, &sig))
    }
}
