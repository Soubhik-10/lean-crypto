//! NIST domain parameters for the supported curves, in canonical form.

#[cfg(feature = "p384")]
pub(crate) mod p384;
#[cfg(feature = "p521")]
pub(crate) mod p521;
