//! Both families sign the supplied bytes deterministically with the empty context.

use crate::{Scheme, Signer, Verifier};

macro_rules! impl_dsa {
    ($family:ident, $params:ident, $scheme:ident) => {
        impl Signer for $family::SigningKey<$family::$params> {
            type Message = [u8];
            type Signature = $family::Signature<$family::$params>;
            type VerifyingKey = $family::VerifyingKey<$family::$params>;
            type Error = $family::Error;

            fn scheme(&self) -> Scheme {
                Scheme::$scheme
            }

            fn verifying_key(&self) -> Self::VerifyingKey {
                self.verifying_key()
            }

            fn sign(&self, message: &[u8]) -> Result<Self::Signature, Self::Error> {
                self.sign_with_context(message, &[])
            }
        }

        impl Verifier for $family::VerifyingKey<$family::$params> {
            type Message = [u8];

            fn scheme(&self) -> Scheme {
                Scheme::$scheme
            }

            fn verify(&self, message: &[u8], signature: &[u8]) -> bool {
                self.verify_with_context(message, &[], signature)
            }
        }
    };
}

#[cfg(feature = "ml-dsa")]
impl_dsa!(lean_ml_dsa, MlDsa44, MlDsa44);
#[cfg(feature = "ml-dsa")]
impl_dsa!(lean_ml_dsa, MlDsa65, MlDsa65);
#[cfg(feature = "slh-dsa")]
impl_dsa!(lean_slh_dsa, Shake256s, SlhDsaShake256s);
#[cfg(feature = "slh-dsa")]
impl_dsa!(lean_slh_dsa, Shake256f, SlhDsaShake256f);
#[cfg(feature = "slh-dsa")]
impl_dsa!(lean_slh_dsa, Shake128s, SlhDsaShake128s);
