//! Pure ML-DSA with a cached signing key and prepared public key.

mod algorithm;
mod polynomial;

use core::fmt;
use hybrid_array::{
    Array, ArraySize,
    sizes::{U1312, U1952, U2420, U3309},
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
    use super::{Error, rand_core};

    #[allow(unnameable_types, reason = "sealed parameter dispatch")]
    pub trait Backend: Sized {
        type Secret;
        type Public;

        fn expand(seed: &[u8; 32]) -> Self::Secret;
        fn public(sk: &Self::Secret) -> (Self::Public, &[u8]);
        fn decode(encoded: &[u8]) -> Self::Public;
        fn sign(
            sk: &Self::Secret,
            message: &[u8],
            context: &[u8],
            len: u8,
            output: &mut [u8],
        ) -> Result<(), Error>;
        fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
            sk: &Self::Secret,
            message: &[u8],
            context: &[u8],
            len: u8,
            rng: &mut R,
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

            fn expand(seed: &[u8; 32]) -> Self::Secret {
                Self::Secret::from_seed(seed, $params.eta)
            }

            fn public(sk: &Self::Secret) -> (Self::Public, &[u8]) {
                (sk.public.clone(), &sk.encoded)
            }

            fn decode(encoded: &[u8]) -> Self::Public {
                Self::Public::from_bytes(encoded)
            }

            fn sign(
                sk: &Self::Secret,
                message: &[u8],
                context: &[u8],
                len: u8,
                output: &mut [u8],
            ) -> Result<(), Error> {
                sk.sign::<$gamma2>($params, message, context, len, &[0; 32], output)
            }

            fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
                sk: &Self::Secret,
                message: &[u8],
                context: &[u8],
                len: u8,
                rng: &mut R,
                output: &mut [u8],
            ) -> Result<(), Error> {
                let mut randomness = Zeroizing::new([0; 32]);
                rng.try_fill_bytes(&mut randomness[..])
                    .map_err(|_| Error::new())?;
                sk.sign::<$gamma2>($params, message, context, len, &randomness, output)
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
pub struct SigningKey<P: MlDsaParams>(P::Secret);

impl<P: MlDsaParams> fmt::Debug for SigningKey<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey").finish_non_exhaustive()
    }
}

impl<P: MlDsaParams> SigningKey<P> {
    /// Generate a key pair from a uniformly random, secret 32-byte seed.
    pub fn from_seed(seed: &[u8; 32]) -> Self {
        Self(P::expand(seed))
    }

    /// Prepare the public key for repeated verification.
    pub fn verifying_key(&self) -> VerifyingKey<P> {
        let (key, bytes) = P::public(&self.0);
        let mut encoded = EncodedKey::<P>::default();
        encoded.copy_from_slice(bytes);
        VerifyingKey { key, encoded }
    }

    /// Deterministic pure ML-DSA. Contexts longer than 255 bytes are rejected.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature<P>, Error> {
        let len = u8::try_from(context.len()).map_err(|_| Error::new())?;
        let mut output = Signature::<P>::default();
        P::sign(&self.0, message, context, len, &mut output)?;
        Ok(output)
    }

    /// Hedged pure ML-DSA. An RNG failure or a context longer than 255 bytes returns an error.
    pub fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
    ) -> Result<Signature<P>, Error> {
        let len = u8::try_from(context.len()).map_err(|_| Error::new())?;
        let mut output = Signature::<P>::default();
        P::sign_randomized(&self.0, message, context, len, rng, &mut output)?;
        Ok(output)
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
