use hybrid_array::sizes::{U16, U32, U64, U128, U7856, U29792, U49856};

use crate::{SlhDsaParams, algorithm, sealed::Algorithm};

macro_rules! parameter_set {
    ($name:ident, $n:ty, $sk:ty, $pk:ty, $sig:ty, $params:ident) => {
        #[doc = concat!("The FIPS 205 ", stringify!($name), " parameter set.")]
        #[derive(Clone, Copy, Debug)]
        pub struct $name;

        impl SlhDsaParams for $name {
            type N = $n;
            type SkLen = $sk;
            type VkLen = $pk;
            type SigLen = $sig;
        }

        impl Algorithm for $name {
            fn public_root(seed: &[u8], _: &[u8], pk_seed: &[u8], root: &mut [u8]) {
                root.copy_from_slice(&algorithm::$params.public_root(seed, pk_seed));
            }

            fn sign(
                sk: &[u8],
                message: &[u8],
                context: &[u8],
                randomness: Option<&[u8]>,
                output: &mut [u8],
            ) -> bool {
                algorithm::$params.sign(sk, message, context, randomness, output)
            }

            fn verify(pk: &[u8], message: &[u8], context: &[u8], signature: &[u8]) -> bool {
                algorithm::$params.verify(pk, message, context, signature)
            }
        }
    };
}

macro_rules! previous_parameter_set {
    ($name:ident, $n:ty, $sk:ty, $pk:ty, $sig:ty) => {
        #[doc = concat!("The FIPS 205 ", stringify!($name), " parameter set.")]
        #[derive(Clone, Copy, Debug)]
        pub struct $name;

        impl SlhDsaParams for $name {
            type N = $n;
            type SkLen = $sk;
            type VkLen = $pk;
            type SigLen = $sig;
        }

        impl Algorithm for $name {
            fn public_root(seed: &[u8], prf: &[u8], pk_seed: &[u8], root: &mut [u8]) {
                crate::legacy::public_root::<slh_dsa::$name>(seed, prf, pk_seed, root);
            }

            fn sign(
                sk: &[u8],
                message: &[u8],
                context: &[u8],
                randomness: Option<&[u8]>,
                output: &mut [u8],
            ) -> bool {
                crate::legacy::sign::<slh_dsa::$name>(sk, message, context, randomness, output)
            }

            fn verify(pk: &[u8], message: &[u8], context: &[u8], signature: &[u8]) -> bool {
                crate::legacy::verify::<slh_dsa::$name>(pk, message, context, signature)
            }
        }
    };
}

parameter_set!(Shake128s, U16, U64, U32, U7856, SHAKE128S);
parameter_set!(Shake256s, U32, U128, U64, U29792, SHAKE256S);
previous_parameter_set!(Shake256f, U32, U128, U64, U49856);
