//! One call includes setup and the entire group. Only public verification
//! inputs reach the experimental variable-time lookup code.
use lean_crypto::Verifier as Facade;
use sha2::Digest;
use signature::Verifier;

pub type Input<'a> = (&'a [u8], &'a [u8]);

macro_rules! groups {
    ($curve:ident, $scheme:ident, $hash:ty) => {
        pub mod $curve {
            use super::*;
            use lean_crypto::ecdsa::$curve::{
                self as native, EncodedPoint, Signature, VerifyingKey,
            };
            use measured_ecdsa::$curve as trial;

            // Local adapter only. The existing signer still returns EncodedPoint.
            pub struct Prepared(pub VerifyingKey);

            impl Facade for Prepared {
                type Message = [u8];

                fn scheme(&self) -> lean_crypto::Scheme {
                    lean_crypto::Scheme::$scheme
                }

                fn verify(&self, msg: &[u8], bytes: &[u8]) -> bool {
                    Signature::from_slice(bytes).is_ok_and(|sig| self.0.verify(msg, &sig).is_ok())
                }
            }

            // For size builds, export only one root and let the linker strip the rest.
            #[cfg_attr(kind = "wire", unsafe(no_mangle))]
            pub fn wire(key: &EncodedPoint, cases: &[Input]) -> bool {
                cases
                    .iter()
                    .all(|(msg, sig)| native::verify(key.as_bytes(), msg, sig))
            }

            #[cfg_attr(kind = "facade", unsafe(no_mangle))]
            pub fn facade(key: &EncodedPoint, cases: &[Input]) -> bool {
                cases.iter().all(|(msg, sig)| key.verify(msg, sig))
            }

            #[cfg_attr(kind = "once", unsafe(no_mangle))]
            pub fn once(key: &EncodedPoint, cases: &[Input]) -> bool {
                let Ok(vk) = VerifyingKey::from_sec1_bytes(key.as_bytes()) else {
                    return false;
                };
                cases.iter().all(|(msg, bytes)| {
                    Signature::from_slice(bytes).is_ok_and(|sig| vk.verify(msg, &sig).is_ok())
                })
            }

            #[cfg_attr(kind = "adapter", unsafe(no_mangle))]
            pub fn adapter(key: &EncodedPoint, cases: &[Input]) -> bool {
                let Ok(vk) = VerifyingKey::from_sec1_bytes(key.as_bytes()) else {
                    return false;
                };
                let prepared = Prepared(vk);
                cases.iter().all(|(msg, bytes)| prepared.verify(msg, bytes))
            }

            fn reuse<const BOTH: bool>(key: &EncodedPoint, cases: &[Input]) -> bool {
                let Ok(vk) = trial::VerifyingKey::from_sec1_bytes(key.as_bytes()) else {
                    return false;
                };
                let g = trial::Multiples::generator();
                let cached = BOTH.then(|| trial::Multiples::of(&vk));
                cases.iter().all(|(msg, bytes)| {
                    let Ok(sig) = trial::Signature::from_slice(bytes) else {
                        return false;
                    };
                    let digest: [u8; native::DIGEST_BYTES] = <$hash>::digest(msg).into();
                    match &cached {
                        Some(q) => g.verify(q, &digest, &sig),
                        None => g.verify(&trial::Multiples::of(&vk), &digest, &sig),
                    }
                })
            }

            #[cfg_attr(kind = "generator", unsafe(no_mangle))]
            pub fn generator(key: &EncodedPoint, cases: &[Input]) -> bool {
                reuse::<false>(key, cases)
            }

            #[cfg_attr(kind = "both", unsafe(no_mangle))]
            pub fn both(key: &EncodedPoint, cases: &[Input]) -> bool {
                reuse::<true>(key, cases)
            }

            pub type Group = fn(&EncodedPoint, &[Input]) -> bool;
            pub const ROUTES: [(&str, Group); 6] = [
                ("wire", wire),
                ("facade", facade),
                ("once", once),
                ("adapter", adapter),
                ("generator", generator),
                ("both", both),
            ];
        }
    };
}

#[cfg(not(only = "p521"))]
groups!(p384, EcdsaP384, sha2::Sha384);
#[cfg(not(only = "p384"))]
groups!(p521, EcdsaP521, sha2::Sha512);
