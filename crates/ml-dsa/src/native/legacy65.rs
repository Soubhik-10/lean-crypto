//! Existing ML-DSA-65 backend while ML-DSA-44 migrates to the native core.

use super::{Error, MlDsa65, MlDsaParams, private::Backend, rand_core};
use hybrid_array::sizes::{U1952, U3309};
use ml_dsa::{EncodedVerifyingKey, Keypair};

type Params = ml_dsa::MlDsa65;

impl MlDsaParams for MlDsa65 {
    type VerifyingKeySize = U1952;
    type SignatureSize = U3309;
}

#[allow(
    unnameable_types,
    missing_debug_implementations,
    reason = "sealed parameter storage"
)]
pub struct Secret {
    signing: ml_dsa::SigningKey<Params>,
    encoded: EncodedVerifyingKey<Params>,
}

impl Backend for MlDsa65 {
    type Secret = Secret;
    type Public = ml_dsa::VerifyingKey<Params>;

    fn expand(seed: &[u8; 32]) -> Self::Secret {
        let signing = ml_dsa::SigningKey::from_seed(seed.into());
        let encoded = signing.verifying_key().encode();
        Secret { signing, encoded }
    }

    fn public(sk: &Self::Secret) -> (Self::Public, &[u8]) {
        (sk.signing.verifying_key(), &sk.encoded)
    }

    fn decode(encoded: &[u8]) -> Self::Public {
        let bytes = <&EncodedVerifyingKey<Params>>::try_from(encoded).expect("fixed key width");
        Self::Public::decode(bytes)
    }

    fn sign(
        sk: &Self::Secret,
        message: &[u8],
        context: &[u8],
        _len: u8,
        output: &mut [u8],
    ) -> Result<(), Error> {
        let sig = sk
            .signing
            .expanded_key()
            .sign_deterministic(message, context)?;
        output.copy_from_slice(&sig.encode());
        Ok(())
    }

    fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
        sk: &Self::Secret,
        message: &[u8],
        context: &[u8],
        _len: u8,
        rng: &mut R,
        output: &mut [u8],
    ) -> Result<(), Error> {
        let sig = sk
            .signing
            .expanded_key()
            .sign_randomized(message, context, rng)?;
        output.copy_from_slice(&sig.encode());
        Ok(())
    }

    fn verify(pk: &Self::Public, message: &[u8], context: &[u8], signature: &[u8]) -> bool {
        let Ok(bytes) = <&ml_dsa::EncodedSignature<Params>>::try_from(signature) else {
            return false;
        };
        ml_dsa::Signature::decode(bytes)
            .is_some_and(|sig| pk.verify_with_context(message, context, &sig))
    }
}
