//! Fixed program identity of the pinned aggregation guest.

/// Reference revision whose program, transcript, encoding and security parameters are supported.
pub const REFERENCE_REVISION: &str = "5693a0f899bf77f02e59c567e88c8ac22302555a";

/// Number of u64 words in the pinned stacked aggregation bytecode.
pub const PROGRAM_WORDS: usize = 1 << BYTECODE_VARIABLES;

/// Number of coordinates in the aggregate's deferred bytecode evaluation point.
/// The reference guest has log size 19 with 4 additional bus bits.
pub const BYTECODE_VARIABLES: usize = 23;

/// Bytes per deferred field element, as three little-endian u64 limbs.
pub const FIELD_BYTES: usize = 24;

/// Wire size of the deferred evaluation point and its claimed value.
pub const DEFERRED_BYTES: usize = (BYTECODE_VARIABLES + 1) * FIELD_BYTES;

/// Keccak-256 of the reference protocol tag followed by the little-endian program words.
/// Matches protocol 13 in the reference's `protocol_version_pins_the_guest` test.
pub const PROGRAM_IV: [u8; 32] = [
    0x80, 0xac, 0x70, 0xec, 0x3b, 0xa1, 0x0d, 0x1e, 0x2d, 0x31, 0x6e, 0xd2, 0x59, 0xab, 0x9a, 0xd4,
    0x49, 0x3f, 0xb9, 0x47, 0x45, 0x82, 0x6e, 0x91, 0x77, 0xb8, 0xc9, 0x76, 0x43, 0x30, 0xf2, 0x51,
];
