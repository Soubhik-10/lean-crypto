//! ECDSA over P-384 with SHA-384 and fixed-width SEC1/raw signature encodings.

use crate::{api::uint, arithmetic::Modulus, point::Curve};

/// Size of a SHA-384 digest.
pub const DIGEST_BYTES: usize = 48;
/// Size of a big-endian private scalar.
pub const SECRET_KEY_BYTES: usize = 48;
/// Size of an uncompressed SEC1 public key including its prefix.
pub const PUBLIC_KEY_BYTES: usize = 97;
/// Size of a raw big-endian `r || s` signature.
pub const SIGNATURE_BYTES: usize = 96;

// NIST SP 800-186 section 3.2.1.4; a = -3, cofactor h = 1.
pub(crate) const CURVE: Curve<6> = Curve {
    field: Modulus::new(uint(
        "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF",
    )),
    order: Modulus::new(uint(
        "FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973",
    )),
    b: uint(
        "B3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF",
    ),
    gx: uint(
        "AA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7",
    ),
    gy: uint(
        "3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F",
    ),
    bits: 384,
    bytes: SECRET_KEY_BYTES,
};

crate::api::curve_api!(6, sha2::Sha384);
