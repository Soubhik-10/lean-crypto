//! Pure ML-DSA with a cached signing key and prepared public key.

mod algorithm;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
mod matrix_batch;
mod polynomial;

use core::fmt;
use hybrid_array::{
    Array, ArraySize,
    sizes::{U1312, U1952, U2420, U3309},
    typenum::Unsigned,
};
pub use signature::{Error, rand_core};
use zeroize::Zeroizing;

/// Parameter sets supported by this crate.
pub trait MlDsaParams: private::Backend {
    /// Number of bytes in the FIPS 204 public key.
    type VerifyingKeySize: ArraySize;
    /// Number of bytes in the FIPS 204 signature.
    type SignatureSize: ArraySize;
}

/// ML-DSA-44 parameter set from FIPS 204.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MlDsa44;

/// ML-DSA-65 parameter set from FIPS 204.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct MlDsa65;

/// A raw FIPS 204 signature.
pub type Signature<P> = Array<u8, <P as MlDsaParams>::SignatureSize>;
type EncodedKey<P> = Array<u8, <P as MlDsaParams>::VerifyingKeySize>;

mod private {
    use super::{Error, MlDsaParams, SigningKey};

    #[allow(unnameable_types, reason = "sealed parameter dispatch")]
    pub trait Backend: Sized {
        type Secret;
        type Public: Clone;

        fn expand(seed: &[u8; 32]) -> SigningKey<Self>
        where
            Self: MlDsaParams;
        fn decode(encoded: &[u8]) -> Self::Public;
        fn sign(
            sk: &Self::Secret,
            pk: &Self::Public,
            message: &[u8],
            context: &[u8],
            random: &[u8; 32],
            output: &mut [u8],
        ) -> Result<(), Error>;
        fn verify(pk: &Self::Public, message: &[u8], context: &[u8], signature: &[u8]) -> bool;
    }
}

macro_rules! native_params {
    ($name:ident, $pk_size:ty, $sig_size:ty, $k:expr, $l:expr, $pk:expr, $gamma2:expr, $params:expr) => {
        impl MlDsaParams for $name {
            type VerifyingKeySize = $pk_size;
            type SignatureSize = $sig_size;
        }

        impl private::Backend for $name {
            type Secret = algorithm::Secret<$k, $l, $pk>;
            type Public = algorithm::Public<$k, $l>;

            fn expand(seed: &[u8; 32]) -> SigningKey<Self> {
                Self::Secret::from_seed(seed, $params.eta)
            }

            fn decode(encoded: &[u8]) -> Self::Public {
                Self::Public::from_bytes(encoded)
            }

            fn sign(
                sk: &Self::Secret,
                pk: &Self::Public,
                message: &[u8],
                context: &[u8],
                random: &[u8; 32],
                output: &mut [u8],
            ) -> Result<(), Error> {
                sk.sign::<$gamma2>($params, pk, message, context, random, output)
            }

            fn verify(pk: &Self::Public, message: &[u8], context: &[u8], signature: &[u8]) -> bool {
                pk.verify::<$gamma2>($params, message, context, signature)
            }
        }
    };
}

native_params!(MlDsa44, U1312, U2420, 4, 4, 1312, 95_232, algorithm::ML44);
native_params!(MlDsa65, U1952, U3309, 6, 5, 1952, 261_888, algorithm::ML65);

/// An expanded signing key. Reuse it across messages.
pub struct SigningKey<P: MlDsaParams> {
    secret: P::Secret,
    public: VerifyingKey<P>,
}

impl<P: MlDsaParams> fmt::Debug for SigningKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey").finish_non_exhaustive()
    }
}

impl<P: MlDsaParams> SigningKey<P> {
    /// Generate a key pair from a uniformly random, secret 32-byte seed.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        P::expand(seed)
    }

    /// Borrow the prepared public key without copying the expanded matrix.
    pub const fn verifying_key_ref(&self) -> &VerifyingKey<P> {
        &self.public
    }

    /// Copy the prepared public key for use independently of the signing key.
    pub fn verifying_key(&self) -> VerifyingKey<P> {
        VerifyingKey {
            key: self.public.key.clone(),
            encoded: self.public.encoded.clone(),
        }
    }

    /// Deterministic pure ML-DSA. Contexts longer than 255 bytes are rejected.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature<P>, Error> {
        self.sign_inner(message, context, &[0; 32])
    }

    /// Hedged pure ML-DSA. An RNG failure or a context longer than 255 bytes returns an error.
    pub fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
    ) -> Result<Signature<P>, Error> {
        if context.len() > 255 {
            return Err(Error::new());
        }
        let mut random = Zeroizing::new([0; 32]);
        rng.try_fill_bytes(&mut random[..])
            .map_err(|_| Error::new())?;
        self.sign_inner(message, context, &random)
    }

    fn sign_inner(
        &self,
        message: &[u8],
        context: &[u8],
        random: &[u8; 32],
    ) -> Result<Signature<P>, Error> {
        let mut output = Signature::<P>::default();
        self.sign_into_inner(message, context, random, output.as_mut_slice())?;
        Ok(output)
    }

    /// Write a deterministic pure ML-DSA signature into an exact-length buffer.
    ///
    /// An invalid context or output length, or signing exhaustion, leaves the
    /// output unchanged and returns an error.
    pub fn sign_with_context_into(
        &self,
        message: &[u8],
        context: &[u8],
        output: &mut [u8],
    ) -> Result<(), Error> {
        if context.len() > 255 || output.len() != P::SignatureSize::USIZE {
            return Err(Error::new());
        }
        self.sign_into_inner(message, context, &[0; 32], output)
    }

    /// Write a hedged pure ML-DSA signature into an exact-length buffer.
    ///
    /// Invalid context or output length is rejected before reading the RNG.
    /// Any returned error leaves the output unchanged.
    pub fn sign_randomized_into<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
        output: &mut [u8],
    ) -> Result<(), Error> {
        if context.len() > 255 || output.len() != P::SignatureSize::USIZE {
            return Err(Error::new());
        }
        let mut random = Zeroizing::new([0; 32]);
        rng.try_fill_bytes(&mut random[..])
            .map_err(|_| Error::new())?;
        self.sign_into_inner(message, context, &random, output)
    }

    fn sign_into_inner(
        &self,
        message: &[u8],
        context: &[u8],
        random: &[u8; 32],
        output: &mut [u8],
    ) -> Result<(), Error> {
        P::sign(
            &self.secret,
            &self.public.key,
            message,
            context,
            random,
            output,
        )
    }
}

/// A prepared verification key with its raw FIPS 204 encoding.
pub struct VerifyingKey<P: MlDsaParams> {
    encoded: EncodedKey<P>,
    key: P::Public,
}

impl<P: MlDsaParams> fmt::Debug for VerifyingKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifyingKey")
            .field("encoded", &self.encoded)
            .finish_non_exhaustive()
    }
}

impl<P: MlDsaParams> TryFrom<&[u8]> for VerifyingKey<P> {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        let encoded = EncodedKey::<P>::try_from(bytes).map_err(|_| Error::new())?;
        Ok(Self {
            key: P::decode(&encoded),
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
    /// Verify a pure ML-DSA signature for the supplied message and context.
    pub fn verify_with_context(&self, message: &[u8], context: &[u8], signature: &[u8]) -> bool {
        P::verify(&self.key, message, context, signature)
    }
}
