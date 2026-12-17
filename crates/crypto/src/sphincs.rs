//! leanSPHINCS keys and the low-level `lean_sphincs` API.

use crate::{Scheme, Signer, Verifier};
use core::fmt;

pub use lean_sphincs::{
    B256, MESSAGE_BYTES, Message, PUBLIC_KEY_BYTES, PublicKey, SIGNATURE_BYTES, SignError,
    Signature, key_gen, sign, verify,
};

/// A borrowed secret seed for deterministic leanSPHINCS signing.
///
/// The caller must keep the seed secret, supply domain-separated 36-byte
/// messages and track the limit of 340,000 distinct messages per seed.
pub struct SigningKey<'a>(&'a B256);

impl<'a> SigningKey<'a> {
    /// Borrows a uniformly random 32-byte seed without deriving the public key.
    pub const fn from_seed(seed: &'a B256) -> Self {
        Self(seed)
    }
}

impl fmt::Debug for SigningKey<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SigningKey").finish_non_exhaustive()
    }
}

impl Signer for SigningKey<'_> {
    type Message = Message;
    type Signature = Signature;
    type VerifyingKey = VerifyingKey;
    type Error = SignError;

    fn scheme(&self) -> Scheme {
        Scheme::LeanSphincs
    }

    /// Derives the public key on each call. Reuse the result for repeated checks.
    fn verifying_key(&self) -> VerifyingKey {
        VerifyingKey(key_gen(self.0))
    }

    fn sign(&self, message: &Message) -> Result<Signature, SignError> {
        sign(self.0, message)
    }
}

/// A leanSPHINCS verification key constructed from the encoded public key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyingKey(pub PublicKey);

impl Verifier for VerifyingKey {
    type Message = Message;

    fn scheme(&self) -> Scheme {
        Scheme::LeanSphincs
    }

    fn verify(&self, message: &Message, signature: &[u8]) -> bool {
        verify(&self.0, message, signature)
    }
}
