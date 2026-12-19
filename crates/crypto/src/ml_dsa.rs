//! Pure ML-DSA. The signing traits use an empty context and deterministic signing.

use crate::{ParameterSet, Scheme, Signer, Verifier};
pub use lean_ml_dsa::*;

impl ParameterSet for MlDsa44 {
    const SCHEME: Scheme = Scheme::MlDsa44;
}

impl ParameterSet for MlDsa65 {
    const SCHEME: Scheme = Scheme::MlDsa65;
}

impl<P: MlDsaParams + ParameterSet> Signer for SigningKey<P> {
    type Message = [u8];
    type Signature = Signature<P>;
    type VerifyingKey = VerifyingKey<P>;
    type Error = Error;

    fn scheme(&self) -> Scheme {
        P::SCHEME
    }

    fn verifying_key(&self) -> Self::VerifyingKey {
        self.verifying_key()
    }

    fn sign(&self, message: &[u8]) -> Result<Self::Signature, Error> {
        self.sign_with_context(message, &[])
    }
}

impl<P: MlDsaParams + ParameterSet> Verifier for VerifyingKey<P> {
    type Message = [u8];

    fn scheme(&self) -> Scheme {
        P::SCHEME
    }

    fn verify(&self, message: &[u8], signature: &[u8]) -> bool {
        self.verify_with_context(message, &[], signature)
    }
}
