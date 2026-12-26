#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

use core::fmt;
use hybrid_array::{Array, ArraySize, typenum::Unsigned};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

pub use signature::{Error, rand_core};

mod algorithm;
mod params;
pub use params::{Shake128s, Shake256f, Shake256s};

mod sealed {
    #[allow(unnameable_types, reason = "Seals the parameter sets")]
    pub trait Algorithm {
        const TOP_TREE_CACHE_LEN: usize;

        fn public_root(seed: &[u8], pk_seed: &[u8], root: &mut [u8]);
        fn prepare_top_tree(sk: &[u8], nodes: &mut [u8]) -> bool;
        fn sign(
            sk: &[u8],
            message: &[u8],
            context: &[u8],
            randomness: Option<&[u8]>,
            output: &mut [u8],
            top_nodes: Option<&[u8]>,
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

/// An SLH-DSA signing key. Use [`Self::from_bytes_checked`] to check the embedded root.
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
    /// Required buffer length for [`Self::prepare`].
    pub const TOP_TREE_CACHE_LEN: usize = P::TOP_TREE_CACHE_LEN;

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
        P::public_root(seed, pk_seed, root);
        key
    }

    /// Import a raw key and recompute the public root for this parameter set.
    ///
    /// This builds the top XMSS tree once without retaining a cache. The root
    /// does not depend on `SK.prf`, so callers must still authenticate the key.
    pub fn from_bytes_checked(bytes: &[u8]) -> Result<Self, Error> {
        let key = Self::try_from(bytes)?;
        let n = P::N::USIZE;
        let (pk_seed, root) = key.0[2 * n..].split_at(n);
        let mut computed = Array::<u8, P::N>::default();
        P::public_root(&key.0[..n], pk_seed, &mut computed);
        if computed.as_slice() != root {
            return Err(Error::new());
        }
        Ok(key)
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

    /// Build the public top XMSS tree for repeated signing with this key.
    ///
    /// The buffer must have [`Self::TOP_TREE_CACHE_LEN`] bytes. Preparation
    /// also checks that the computed root matches the key's embedded public root.
    /// The buffer contains public nodes and is borrowed for as long as the
    /// prepared key is in use.
    pub fn prepare<'a>(&'a self, nodes: &'a mut [u8]) -> Result<PreparedSigningKey<'a, P>, Error> {
        if nodes.len() != Self::TOP_TREE_CACHE_LEN || !P::prepare_top_tree(&self.0, nodes) {
            return Err(Error::new());
        }
        Ok(PreparedSigningKey { key: self, nodes })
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
        self.sign_randomized_inner(message, context, rng, None)
    }

    fn sign_randomized_inner<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
        top_nodes: Option<&[u8]>,
    ) -> Result<Signature<P>, Error> {
        let mut bytes = Array::<u8, P::SigLen>::default();
        self.randomized_into(message, context, rng, top_nodes, bytes.as_mut_slice())?;
        Ok(Signature(bytes))
    }

    fn sign(
        &self,
        message: &[u8],
        context: &[u8],
        top_nodes: Option<&[u8]>,
    ) -> Result<Signature<P>, Error> {
        let mut bytes = Array::<u8, P::SigLen>::default();
        self.sign_into(message, context, None, top_nodes, bytes.as_mut_slice())?;
        Ok(Signature(bytes))
    }

    /// Write a deterministic pure SLH-DSA signature into an exact-length buffer.
    ///
    /// A context longer than 255 bytes or an incorrect output length leaves
    /// the output unchanged and returns an error.
    pub fn sign_with_context_into(
        &self,
        message: &[u8],
        context: &[u8],
        output: &mut [u8],
    ) -> Result<(), Error> {
        self.sign_into(message, context, None, None, output)
    }

    /// Write a randomized pure SLH-DSA signature into an exact-length buffer.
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
        self.randomized_into(message, context, rng, None, output)
    }

    fn randomized_into<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
        top_nodes: Option<&[u8]>,
        output: &mut [u8],
    ) -> Result<(), Error> {
        if context.len() > 255 || output.len() != P::SigLen::USIZE {
            return Err(Error::new());
        }
        let mut random = Zeroizing::new(Array::<u8, P::N>::default());
        rng.try_fill_bytes(random.as_mut_slice())
            .map_err(|_| Error::new())?;
        self.sign_into(message, context, Some(random.as_slice()), top_nodes, output)
    }

    fn sign_into(
        &self,
        message: &[u8],
        context: &[u8],
        randomness: Option<&[u8]>,
        top_nodes: Option<&[u8]>,
        output: &mut [u8],
    ) -> Result<(), Error> {
        if P::sign(&self.0, message, context, randomness, output, top_nodes) {
            Ok(())
        } else {
            Err(Error::new())
        }
    }
}

/// Checks the encoded length without recomputing the embedded public root.
impl<P: SlhDsaParams> TryFrom<&[u8]> for SigningKey<P> {
    type Error = Error;

    fn try_from(bytes: &[u8]) -> Result<Self, Error> {
        Array::try_from(bytes).map(Self).map_err(|_| Error::new())
    }
}

/// A signing key paired with its cached public top XMSS tree.
///
/// Create it with [`SigningKey::prepare`]. The cache does not change between
/// signatures. Verification and signature encoding are the same as for
/// [`SigningKey`].
pub struct PreparedSigningKey<'a, P: SlhDsaParams> {
    key: &'a SigningKey<P>,
    nodes: &'a [u8],
}

impl<P: SlhDsaParams> fmt::Debug for PreparedSigningKey<'_, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PreparedSigningKey").finish_non_exhaustive()
    }
}

impl<P: SlhDsaParams> PreparedSigningKey<'_, P> {
    /// Sign deterministically in pure mode with at most 255 bytes of context.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature<P>, Error> {
        self.key.sign(message, context, Some(self.nodes))
    }

    /// Sign in pure mode using fresh randomness. An RNG failure returns an error.
    pub fn sign_randomized<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
    ) -> Result<Signature<P>, Error> {
        self.key
            .sign_randomized_inner(message, context, rng, Some(self.nodes))
    }

    /// Sign into an exact-length buffer using the cached top tree.
    /// Errors leave the output unchanged.
    pub fn sign_with_context_into(
        &self,
        message: &[u8],
        context: &[u8],
        output: &mut [u8],
    ) -> Result<(), Error> {
        self.key
            .sign_into(message, context, None, Some(self.nodes), output)
    }

    /// Sign with fresh randomness using the cached top tree. Invalid lengths
    /// are rejected before reading the RNG. Errors leave the output unchanged.
    pub fn sign_randomized_into<R: rand_core::TryCryptoRng + ?Sized>(
        &self,
        message: &[u8],
        context: &[u8],
        rng: &mut R,
        output: &mut [u8],
    ) -> Result<(), Error> {
        self.key
            .randomized_into(message, context, rng, Some(self.nodes), output)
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
