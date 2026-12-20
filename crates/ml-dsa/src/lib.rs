#![no_std]
#![forbid(unsafe_code)]
#![doc = include_str!("../README.md")]

mod native;

pub use native::{
    Error, MlDsa44, MlDsa65, MlDsaParams, Signature, SigningKey, VerifyingKey, rand_core,
};
