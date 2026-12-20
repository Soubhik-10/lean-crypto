//! Parallel Keccak-256 for independent inputs shorter than one rate block.

#[cfg(not(target_feature = "avx2"))]
pub(crate) use wide::u64x2 as Word;
#[cfg(target_feature = "avx2")]
pub(crate) use wide::u64x4 as Word;

#[cfg(not(target_feature = "avx2"))]
pub(crate) const WIDTH: usize = 2;
#[cfg(target_feature = "avx2")]
pub(crate) const WIDTH: usize = 4;

const STATE_LANES: usize = 25;
const RATE_LANES: usize = 17;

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

#[inline(always)]
fn rotate<const N: i32>(word: Word) -> Word {
    if N == 0 {
        word
    } else {
        (word << N as u32) | (word >> (64 - N) as u32)
    }
}

#[inline(always)]
fn round(state: &mut [Word; STATE_LANES], constant: u64) {
    let c0 = state[0] ^ state[5] ^ state[10] ^ state[15] ^ state[20];
    let c1 = state[1] ^ state[6] ^ state[11] ^ state[16] ^ state[21];
    let c2 = state[2] ^ state[7] ^ state[12] ^ state[17] ^ state[22];
    let c3 = state[3] ^ state[8] ^ state[13] ^ state[18] ^ state[23];
    let c4 = state[4] ^ state[9] ^ state[14] ^ state[19] ^ state[24];
    let d0 = c4 ^ rotate::<1>(c1);
    let d1 = c0 ^ rotate::<1>(c2);
    let d2 = c1 ^ rotate::<1>(c3);
    let d3 = c2 ^ rotate::<1>(c4);
    let d4 = c3 ^ rotate::<1>(c0);

    // Rho and pi place the lanes directly into their destination rows.
    let b0 = state[0] ^ d0;
    let b1 = rotate::<44>(state[6] ^ d1);
    let b2 = rotate::<43>(state[12] ^ d2);
    let b3 = rotate::<21>(state[18] ^ d3);
    let b4 = rotate::<14>(state[24] ^ d4);
    let b5 = rotate::<28>(state[3] ^ d3);
    let b6 = rotate::<20>(state[9] ^ d4);
    let b7 = rotate::<3>(state[10] ^ d0);
    let b8 = rotate::<45>(state[16] ^ d1);
    let b9 = rotate::<61>(state[22] ^ d2);
    let b10 = rotate::<1>(state[1] ^ d1);
    let b11 = rotate::<6>(state[7] ^ d2);
    let b12 = rotate::<25>(state[13] ^ d3);
    let b13 = rotate::<8>(state[19] ^ d4);
    let b14 = rotate::<18>(state[20] ^ d0);
    let b15 = rotate::<27>(state[4] ^ d4);
    let b16 = rotate::<36>(state[5] ^ d0);
    let b17 = rotate::<10>(state[11] ^ d1);
    let b18 = rotate::<15>(state[17] ^ d2);
    let b19 = rotate::<56>(state[23] ^ d3);
    let b20 = rotate::<62>(state[2] ^ d2);
    let b21 = rotate::<55>(state[8] ^ d3);
    let b22 = rotate::<39>(state[14] ^ d4);
    let b23 = rotate::<41>(state[15] ^ d0);
    let b24 = rotate::<2>(state[21] ^ d1);

    *state = [
        b0 ^ (!b1 & b2) ^ Word::new([constant; WIDTH]),
        b1 ^ (!b2 & b3),
        b2 ^ (!b3 & b4),
        b3 ^ (!b4 & b0),
        b4 ^ (!b0 & b1),
        b5 ^ (!b6 & b7),
        b6 ^ (!b7 & b8),
        b7 ^ (!b8 & b9),
        b8 ^ (!b9 & b5),
        b9 ^ (!b5 & b6),
        b10 ^ (!b11 & b12),
        b11 ^ (!b12 & b13),
        b12 ^ (!b13 & b14),
        b13 ^ (!b14 & b10),
        b14 ^ (!b10 & b11),
        b15 ^ (!b16 & b17),
        b16 ^ (!b17 & b18),
        b17 ^ (!b18 & b19),
        b18 ^ (!b19 & b15),
        b19 ^ (!b15 & b16),
        b20 ^ (!b21 & b22),
        b21 ^ (!b22 & b23),
        b22 ^ (!b23 & b24),
        b23 ^ (!b24 & b20),
        b24 ^ (!b20 & b21),
    ];
}

pub(crate) fn permute(state: &mut [Word; STATE_LANES]) {
    round(state, ROUND_CONSTANTS[0]);
    let mut i = 1;
    while i < ROUND_CONSTANTS.len() - 1 {
        round(state, ROUND_CONSTANTS[i]);
        i += 1;
    }
    round(state, ROUND_CONSTANTS[23]);
}

pub(crate) fn hash<const N: usize>(inputs: [[u8; N]; WIDTH]) -> [[u8; 32]; WIDTH] {
    const { assert!(N < RATE_LANES * 8) };

    let mut state: [Word; STATE_LANES] = core::array::from_fn(|word| {
        if word < N / 8 {
            Word::new(core::array::from_fn(|input| {
                u64::from_le_bytes(inputs[input].as_chunks::<8>().0[word])
            }))
        } else {
            Word::new([0; WIDTH])
        }
    });
    state[N / 8] = Word::new(core::array::from_fn(|input| {
        let mut bytes = [0; 8];
        let mut i = 0;
        while i < N % 8 {
            bytes[i] = inputs[input][N / 8 * 8 + i];
            i += 1;
        }
        bytes[N % 8] = 0x01;
        u64::from_le_bytes(bytes)
    }));
    state[RATE_LANES - 1] |= Word::new([1 << 63; WIDTH]);
    permute(&mut state);

    let words = [
        state[0].to_array(),
        state[1].to_array(),
        state[2].to_array(),
        state[3].to_array(),
    ];
    core::array::from_fn(|input| {
        let mut digest = [0; 32];
        let mut word = 0;
        while word < 4 {
            digest[word * 8..(word + 1) * 8].copy_from_slice(&words[word][input].to_le_bytes());
            word += 1;
        }
        digest
    })
}
