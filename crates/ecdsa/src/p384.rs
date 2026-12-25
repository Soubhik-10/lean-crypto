//! ECDSA over P-384 with SHA-384 and fixed-width SEC1/raw signature encodings.

use crate::{
    arithmetic::Modulus,
    constants::p384 as params,
    point::{Curve, GeneratorTable},
};

/// Size of a SHA-384 digest.
pub const DIGEST_BYTES: usize = 48;
/// Size of a big-endian private scalar.
pub const SECRET_KEY_BYTES: usize = 48;
/// Size of an uncompressed SEC1 public key including its prefix.
pub const PUBLIC_KEY_BYTES: usize = 97;
/// Size of a raw big-endian `r || s` signature.
pub const SIGNATURE_BYTES: usize = 96;

const FIELD: Modulus<6> = Modulus::new(params::FIELD_PRIME);
static GENERATOR_TABLE: GeneratorTable<6> = GeneratorTable::new(&FIELD, params::GENERATOR_COMB);

pub(crate) const CURVE: Curve<6> = Curve {
    field: FIELD,
    order: Modulus::new(params::SCALAR_ORDER),
    b: params::CURVE_B,
    table: &GENERATOR_TABLE,
    bits: 384,
    bytes: SECRET_KEY_BYTES,
};

#[cfg(feature = "native-sha2")]
use crate::sha2::Sha384 as CurveHash;
#[cfg(not(feature = "native-sha2"))]
use sha2::Sha384 as CurveHash;
crate::api::curve_api!(6, CurveHash, rfc6979::bigint::U384, 48);
