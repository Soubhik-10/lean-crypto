use crate::Scheme;

/// Signs messages using a scheme-specific key.
pub trait Signer {
    /// Message accepted by this key, including any required domain separation.
    type Message: ?Sized;
    /// Encoded signature produced by this key.
    type Signature: AsRef<[u8]>;
    /// Public key that verifies this signer's signatures and exposes its encoded bytes.
    type VerifyingKey: Verifier<Message = Self::Message> + AsRef<[u8]>;
    /// Failure reported by the signing algorithm.
    type Error: core::error::Error;

    /// Returns the signature scheme without deriving the public key.
    fn scheme(&self) -> Scheme;

    /// Returns the corresponding public verification key.
    fn verifying_key(&self) -> Self::VerifyingKey;

    /// Signs a message prepared for this scheme.
    ///
    /// # Errors
    ///
    /// Returns the scheme's error if signing fails.
    fn sign(&self, message: &Self::Message) -> Result<Self::Signature, Self::Error>;
}

/// Checks encoded signatures against a public key.
pub trait Verifier {
    /// Message accepted by this key.
    type Message: ?Sized;

    /// Returns the signature scheme.
    fn scheme(&self) -> Scheme;

    /// Returns false for malformed or invalid signatures.
    fn verify(&self, message: &Self::Message, signature: &[u8]) -> bool;
}
