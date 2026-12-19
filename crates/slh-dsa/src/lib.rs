#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

use core::fmt;
use hybrid_array::Array;

pub use slh_dsa::{
    ParameterSet as SlhDsaParams, Shake128s, Shake256f, Shake256s,
    signature::{Error, rand_core},
};

/// An SLH-DSA signing key. Import only trusted, intact secret key encodings.
pub struct SigningKey<P: SlhDsaParams>(slh_dsa::SigningKey<P>);

impl<P: SlhDsaParams> fmt::Debug for SigningKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey").finish_non_exhaustive()
    }
}

impl<P: SlhDsaParams> SigningKey<P> {
    /// Generate a new key using the caller's cryptographic random number generator.
    pub fn new<R: rand_core::CryptoRng + ?Sized>(rng: &mut R) -> Self {
        Self(slh_dsa::SigningKey::new(rng))
    }

    /// Export the raw secret key. Protect this copy and erase it after use.
    pub fn to_bytes(&self) -> Array<u8, P::SkLen> {
        self.0.to_bytes()
    }

    /// Return the public key stored with this signing key.
    pub fn verifying_key(&self) -> VerifyingKey<P> {
        VerifyingKey(self.0.as_ref().to_bytes())
    }

    /// Sign deterministically in pure mode with at most 255 bytes of context.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature<P>, Error> {
        let signature = self.0.try_sign_with_context(message, context, None)?;
        Ok(Signature(signature.to_bytes()))
    }

    /// Sign in pure mode using fresh randomness. An RNG failure returns an error.
    pub fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
    ) -> Result<Signature<P>, Error> {
        if context.len() > 255 {
            return Err(Error::new());
        }
        // RustCrypto requires exactly n random bytes. PK.seed || PK.root is 2n bytes.
        let mut buffer = Array::<u8, P::VkLen>::default();
        let n = buffer.len() / 2;
        let random = &mut buffer[..n];
        rng.try_fill_bytes(random).map_err(|_| Error::new())?;
        let signature = self
            .0
            .try_sign_with_context(message, context, Some(random))?;
        Ok(Signature(signature.to_bytes()))
    }
}

/// Checks the encoded length without recomputing the embedded public root.
impl<P: SlhDsaParams> TryFrom<&[u8]> for SigningKey<P> {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        slh_dsa::SigningKey::try_from(bytes).map(Self)
    }
}

/// A public key encoded as `PK.seed || PK.root` for the selected parameter set.
#[derive(Clone, Debug)]
pub struct VerifyingKey<P: SlhDsaParams>(Array<u8, P::VkLen>);

impl<P: SlhDsaParams> TryFrom<&[u8]> for VerifyingKey<P> {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Array::try_from(bytes).map(Self).map_err(|_| Error::new())
    }
}

impl<P: SlhDsaParams> AsRef<[u8]> for VerifyingKey<P> {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl<P: SlhDsaParams> VerifyingKey<P> {
    /// Verify a raw pure-mode signature, rejecting contexts longer than 255 bytes.
    pub fn verify_with_context(&self, message: &[u8], context: &[u8], signature: &[u8]) -> bool {
        if context.len() > 255 {
            return false;
        }
        let Ok(signature) = slh_dsa::Signature::<P>::try_from(signature) else {
            return false;
        };
        slh_dsa::VerifyingKey::<P>::from(self.0.clone())
            .try_verify_with_context(message, context, &signature)
            .is_ok()
    }
}

/// A fixed-size FIPS 205 signature for the selected parameter set.
#[derive(Clone, Debug)]
pub struct Signature<P: SlhDsaParams>(Array<u8, P::SigLen>);

impl<P: SlhDsaParams> AsRef<[u8]> for Signature<P> {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}
