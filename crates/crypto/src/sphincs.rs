//! Standalone leanSPHINCS 160-v1 keys and the low-level `lean_sphincs` API.

use crate::{Scheme, Signer, Verifier};

pub use lean_sphincs::{
    B256, MESSAGE_BYTES, Message, PUBLIC_KEY_BYTES, PublicKey, SIGNATURE_BYTES, SIGNATURE_LIMIT,
    SignError, Signature, SigningKey, key_gen, sign, verify,
};

impl Signer for SigningKey<'_> {
    type Message = Message;
    type Signature = Signature;
    type VerifyingKey = VerifyingKey;
    type Error = SignError;

    fn scheme(&self) -> Scheme {
        Scheme::LeanSphincs160
    }

    fn verifying_key(&self) -> VerifyingKey {
        self.public_key().into()
    }

    fn sign(&self, message: &Message) -> Result<Signature, SignError> {
        SigningKey::sign(self, message)
    }
}

/// A leanSPHINCS verification key constructed from the encoded public key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyingKey(pub PublicKey);

impl From<PublicKey> for VerifyingKey {
    fn from(key: PublicKey) -> Self {
        Self(key)
    }
}

impl AsRef<[u8]> for VerifyingKey {
    fn as_ref(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl Verifier for VerifyingKey {
    type Message = Message;

    fn scheme(&self) -> Scheme {
        Scheme::LeanSphincs160
    }

    fn verify(&self, message: &Message, signature: &[u8]) -> bool {
        verify(&self.0, message, signature)
    }
}
