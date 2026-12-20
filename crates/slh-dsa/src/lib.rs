#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

use core::fmt;
use hybrid_array::{Array, ArraySize, typenum::Unsigned};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

pub use signature::{Error, rand_core};

mod algorithm;
mod legacy;
mod params;
pub use params::{Shake128s, Shake256f, Shake256s};

mod sealed {
    #[allow(unnameable_types, reason = "Seals the parameter sets")]
    pub trait Algorithm {
        fn public_root(seed: &[u8], prf: &[u8], pk_seed: &[u8], root: &mut [u8]);
        fn sign(
            sk: &[u8],
            message: &[u8],
            context: &[u8],
            randomness: Option<&[u8]>,
            output: &mut [u8],
        ) -> bool;
        fn verify(pk: &[u8], message: &[u8], context: &[u8], signature: &[u8]) -> bool;
    }
}

/// A supported SHAKE parameter set from FIPS 205.
pub trait SlhDsaParams: sealed::Algorithm + Clone + fmt::Debug {
    /// Width in bytes of a seed or hash output.
    type N: ArraySize;
    /// Width in bytes of the encoded signing key.
    type SkLen: ArraySize;
    /// Width in bytes of the encoded verifying key.
    type VkLen: ArraySize;
    /// Width in bytes of the encoded signature.
    type SigLen: ArraySize;
}

/// An SLH-DSA signing key. Import only trusted, intact secret key encodings.
pub struct SigningKey<P: SlhDsaParams>(Array<u8, P::SkLen>);

impl<P: SlhDsaParams> fmt::Debug for SigningKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey").finish_non_exhaustive()
    }
}

impl<P: SlhDsaParams> Drop for SigningKey<P> {
    fn drop(&mut self) {
        self.0.as_mut_slice().zeroize();
    }
}

impl<P: SlhDsaParams> ZeroizeOnDrop for SigningKey<P> {}

impl<P: SlhDsaParams> SigningKey<P> {
    /// Generate a new key using the caller's cryptographic random number generator.
    pub fn new<R: rand_core::CryptoRng + ?Sized>(rng: &mut R) -> Self {
        let n = P::N::USIZE;
        let mut key = Self(Array::default());
        let (seed, rest) = key.0.split_at_mut(n);
        let (prf, rest) = rest.split_at_mut(n);
        let (pk_seed, root) = rest.split_at_mut(n);
        rng.fill_bytes(seed);
        rng.fill_bytes(prf);
        rng.fill_bytes(pk_seed);
        P::public_root(seed, prf, pk_seed, root);
        key
    }

    /// Export the raw secret key. Protect this copy and erase it after use.
    pub fn to_bytes(&self) -> Array<u8, P::SkLen> {
        self.0.clone()
    }

    /// Return the public key stored with this signing key.
    pub fn verifying_key(&self) -> VerifyingKey<P> {
        let mut key = Array::default();
        key.copy_from_slice(&self.0[2 * P::N::USIZE..]);
        VerifyingKey(key)
    }

    /// Sign deterministically in pure mode with at most 255 bytes of context.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature<P>, Error> {
        self.sign(message, context, None)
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
        let mut random = Zeroizing::new(Array::<u8, P::N>::default());
        rng.try_fill_bytes(random.as_mut_slice())
            .map_err(|_| Error::new())?;
        self.sign(message, context, Some(random.as_slice()))
    }

    fn sign(
        &self,
        message: &[u8],
        context: &[u8],
        randomness: Option<&[u8]>,
    ) -> Result<Signature<P>, Error> {
        let mut bytes = Array::<u8, P::SigLen>::default();
        if !P::sign(&self.0, message, context, randomness, &mut bytes) {
            return Err(Error::new());
        }
        Ok(Signature(bytes))
    }
}

/// Checks the encoded length without recomputing the embedded public root.
impl<P: SlhDsaParams> TryFrom<&[u8]> for SigningKey<P> {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Array::try_from(bytes).map(Self).map_err(|_| Error::new())
    }
}

/// A public key encoded as the public seed and public root for the parameter set.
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
        P::verify(&self.0, message, context, signature)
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
