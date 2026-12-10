//! Fixed program identity of the pinned aggregation guest.

/// Reference revision whose program, transcript, encoding and security parameters are supported.
pub const REFERENCE_REVISION: &str = "c61a17c4349fc810cb3715cf6d7ae71a871da365";

/// Number of u64 words in the pinned stacked aggregation bytecode.
pub const PROGRAM_WORDS: usize = 8_388_608;

/// Number of coordinates in the aggregate's deferred bytecode evaluation point.
pub const BYTECODE_VARIABLES: usize = 23;

/// Keccak-256 of the reference protocol tag followed by the little-endian program words.
pub const PROGRAM_IV: [u8; 32] = [
    141, 117, 189, 199, 118, 38, 134, 183, 0, 35, 57, 229, 217, 65, 199, 134, 203, 214, 94, 84, 30,
    72, 185, 123, 175, 57, 98, 37, 185, 21, 216, 125,
];
