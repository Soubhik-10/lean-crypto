//! Fixed program identity of the pinned aggregation guest.

/// Reference revision whose program, transcript, encoding and security parameters are supported.
pub const REFERENCE_REVISION: &str = "f0e952ad405402a2b092b39ba744c1efa8481ded";

/// Number of u64 words in the pinned stacked aggregation bytecode.
pub const PROGRAM_WORDS: usize = 8_388_608;

/// Number of coordinates in the aggregate's deferred bytecode evaluation point.
pub const BYTECODE_VARIABLES: usize = 23;

/// Keccak-256 of the reference protocol tag followed by the little-endian program words.
pub const PROGRAM_IV: [u8; 32] = [
    251, 62, 191, 136, 97, 107, 225, 18, 79, 79, 222, 190, 190, 60, 4, 202, 131, 167, 137, 44, 157,
    196, 26, 62, 210, 62, 25, 141, 27, 14, 45, 29,
];
