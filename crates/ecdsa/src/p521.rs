//! ECDSA over P-521 with SHA-512 and fixed-width SEC1/raw signature encodings.

use crate::{
    arithmetic::Modulus,
    constants::p521 as params,
    point::{Curve, GeneratorTable},
};

/// Size of a SHA-512 digest.
pub const DIGEST_BYTES: usize = 64;
/// Size of a big-endian private scalar with seven unused high bits.
pub const SECRET_KEY_BYTES: usize = 66;
/// Size of an uncompressed SEC1 public key including its prefix.
pub const PUBLIC_KEY_BYTES: usize = 133;
/// Size of a raw big-endian `r || s` signature with 66 bytes per component.
pub const SIGNATURE_BYTES: usize = 132;

const FIELD: Modulus<9> = Modulus::p521_field(params::FIELD_PRIME);
static GENERATOR_TABLE: GeneratorTable<9> = GeneratorTable::new(&FIELD, params::GENERATOR_COMB);

pub(crate) const CURVE: Curve<9> = Curve {
    field: FIELD,
    order: Modulus::new(params::SCALAR_ORDER),
    b: params::CURVE_B,
    table: &GENERATOR_TABLE,
    bits: 521,
    bytes: SECRET_KEY_BYTES,
};

#[cfg(feature = "native-sha2")]
use crate::sha2::Sha512 as CurveHash;
#[cfg(not(feature = "native-sha2"))]
use sha2::Sha512 as CurveHash;
crate::api::curve_api!(9, CurveHash, rfc6979::bigint::U576, 72);
