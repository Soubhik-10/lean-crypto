//! Keccak-256 for independent short inputs on x86-64.

use super::super::Node;
use super::NODE_BYTES;
#[cfg(not(target_feature = "avx2"))]
use wide::u64x2 as Word;
#[cfg(target_feature = "avx2")]
use wide::u64x4 as Word;

#[cfg(not(target_feature = "avx2"))]
pub(crate) const WIDTH: usize = 2;
#[cfg(target_feature = "avx2")]
pub(crate) const WIDTH: usize = 4;

const STATE_LANES: usize = 25;
const RATE_LANES: usize = 17; // 136-byte rate for Keccak-256.
const ROUNDS: usize = 24;

// FIPS 202 section 3.2.5, using the same LFSR continuously across rounds.
const ROUND_CONSTANTS: [u64; ROUNDS] = round_constants();

const fn round_constants() -> [u64; ROUNDS] {
    let mut constants = [0; ROUNDS];
    let mut lfsr = 1u8;
    let mut round = 0;
    while round < ROUNDS {
        let mut j = 0;
        while j < 7 {
            constants[round] |= ((lfsr & 1) as u64) << ((1 << j) - 1);
            let feedback = if lfsr & 0x80 != 0 { 0x71 } else { 0 };
            lfsr = (lfsr << 1) ^ feedback;
            j += 1;
        }
        round += 1;
    }
    constants
}

// FIPS 202 section 3.2.2, with lanes laid out as x + 5 * y.
const ROTATIONS: [u32; STATE_LANES] = rotations();

const fn rotations() -> [u32; STATE_LANES] {
    let mut rotations = [0; STATE_LANES];
    let (mut x, mut y) = (1, 0);
    let mut t = 0;
    while t < 24 {
        rotations[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
        (x, y) = (y, (2 * x + 3 * y) % 5);
        t += 1;
    }
    rotations
}

// Keep fixed lane prefixes live across consecutive WOTS+C steps.
#[inline(always)]
pub(super) fn hash<const N: usize>(inputs: [[u8; N]; WIDTH]) -> [Node; WIDTH] {
    const { assert!(N < RATE_LANES * 8) };

    // Each SIMD word holds the same lane from independent sponge states.
    let mut state: [Word; STATE_LANES] = core::array::from_fn(|i| {
        if i < N / 8 {
            Word::new(core::array::from_fn(|input| {
                u64::from_le_bytes(inputs[input].as_chunks::<8>().0[i])
            }))
        } else {
            Word::new([0; WIDTH])
        }
    });
    // The partial lane and Keccak suffix share the same little-endian word.
    state[N / 8] = Word::new(core::array::from_fn(|lane| {
        let mut bytes = [0; 8];
        let mut index = 0;
        while index < N % 8 {
            bytes[index] = inputs[lane][N / 8 * 8 + index];
            index += 1;
        }
        bytes[N % 8] = 0x01;
        u64::from_le_bytes(bytes)
    }));
    state[RATE_LANES - 1] |= Word::new([1 << 63; WIDTH]);
    permute(&mut state);

    let low = state[0].to_array();
    let high = state[1].to_array();
    let tail = state[2].to_array();
    core::array::from_fn(|i| {
        let mut bytes = [0; NODE_BYTES];
        bytes[..8].copy_from_slice(&low[i].to_le_bytes());
        bytes[8..16].copy_from_slice(&high[i].to_le_bytes());
        bytes[16..].copy_from_slice(&tail[i].to_le_bytes()[..NODE_BYTES - 16]);
        Node::new(bytes)
    })
}

#[inline(always)]
fn rotate<const N: u32>(word: Word) -> Word {
    if N == 0 {
        word
    } else {
        (word << N) | (word >> (64 - N))
    }
}

// Keep chi's lane indices constant, like rho/pi, so the compiler avoids a
// runtime indexing loop.
#[inline(always)]
fn chi(rotated: &[Word; STATE_LANES]) -> [Word; STATE_LANES] {
    macro_rules! chi {
        ($i:literal) => {
            rotated[$i]
                ^ (!rotated[($i / 5) * 5 + (($i + 1) % 5)] & rotated[($i / 5) * 5 + (($i + 2) % 5)])
        };
    }
    [
        chi!(0),
        chi!(1),
        chi!(2),
        chi!(3),
        chi!(4),
        chi!(5),
        chi!(6),
        chi!(7),
        chi!(8),
        chi!(9),
        chi!(10),
        chi!(11),
        chi!(12),
        chi!(13),
        chi!(14),
        chi!(15),
        chi!(16),
        chi!(17),
        chi!(18),
        chi!(19),
        chi!(20),
        chi!(21),
        chi!(22),
        chi!(23),
        chi!(24),
    ]
}

#[inline(always)]
fn round_once(state: &mut [Word; STATE_LANES], constant: u64) {
    let parity: [_; 5] = core::array::from_fn(|x| {
        state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20]
    });
    let theta: [_; 5] =
        core::array::from_fn(|x| parity[(x + 4) % 5] ^ rotate::<1>(parity[(x + 1) % 5]));
    macro_rules! lane {
        ($i:literal) => {
            rotate::<{ ROTATIONS[$i] }>(state[$i] ^ theta[$i % 5])
        };
    }
    // Rho and pi move lane (x, y) to (y, (2*x + 3*y) mod 5). List the
    // destination rows explicitly so the compiler emits immediate shifts.
    #[rustfmt::skip]
        let rotated = [
            lane!(0), lane!(6), lane!(12), lane!(18), lane!(24),
            lane!(3), lane!(9), lane!(10), lane!(16), lane!(22),
            lane!(1), lane!(7), lane!(13), lane!(19), lane!(20),
            lane!(4), lane!(5), lane!(11), lane!(17), lane!(23),
            lane!(2), lane!(8), lane!(14), lane!(15), lane!(21),
        ];
    *state = chi(&rotated);
    state[0] ^= Word::new([constant; WIDTH]);
}

#[inline(always)]
fn permute(state: &mut [Word; STATE_LANES]) {
    round_once(state, ROUND_CONSTANTS[0]);
    let mut round = 1;
    while round < ROUNDS - 1 {
        round_once(state, ROUND_CONSTANTS[round]);
        round += 1;
    }
    round_once(state, ROUND_CONSTANTS[ROUNDS - 1]);
}

#[cfg(test)]
mod tests {
    use super::super::{NODE_INPUT_BYTES, PARENT_INPUT_BYTES};
    use super::*;
    use alloy_primitives::keccak256_uncached;

    fn check<const N: usize>(inputs: [&[u8; N]; WIDTH]) {
        let expected =
            inputs.map(|input| Node::from_slice(&keccak256_uncached(input)[..NODE_BYTES]));
        assert_eq!(hash(inputs.map(|input| *input)), expected);
    }

    #[test]
    fn batched_hashes_match_alloy() {
        for pattern in 0u8..=u8::MAX {
            let inputs: [[u8; PARENT_INPUT_BYTES]; WIDTH] = core::array::from_fn(|lane| {
                core::array::from_fn(|i| pattern.wrapping_add((i + lane * 83) as u8))
            });
            check(inputs.each_ref());
            check(
                inputs
                    .each_ref()
                    .map(|input| input.first_chunk::<NODE_INPUT_BYTES>().unwrap()),
            );
        }
    }
}
