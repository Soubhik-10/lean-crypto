//! `Keccak-f[1600]`, adapted from the in-house scalar Keccak permutation.
use zeroize::Zeroizing;

const ROUND_CONSTANTS: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

// Keep addressable scratch in guarded arrays: SHAKE can hold secret material.
pub(crate) fn permute(state: &mut [u64; 25]) {
    const ROTATIONS: [u32; 25] = [
        0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56,
        14,
    ];
    let mut columns = Zeroizing::new([0u64; 5]);
    let mut work = Zeroizing::new([0u64; 25]);
    for rc in ROUND_CONSTANTS {
        for x in 0..5 {
            columns[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
        }
        for y in 0..5 {
            for x in 0..5 {
                state[x + 5 * y] ^= columns[(x + 4) % 5] ^ columns[(x + 1) % 5].rotate_left(1);
                work[y + 5 * ((2 * x + 3 * y) % 5)] =
                    state[x + 5 * y].rotate_left(ROTATIONS[x + 5 * y]);
            }
        }
        for y in 0..5 {
            for x in 0..5 {
                state[x + 5 * y] =
                    work[x + 5 * y] ^ (!work[(x + 1) % 5 + 5 * y] & work[(x + 2) % 5 + 5 * y]);
            }
        }
        state[0] ^= rc;
    }
}
