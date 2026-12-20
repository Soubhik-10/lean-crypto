//! Parallel Keccak-256 for independent inputs shorter than one rate block.

#[path = "../../ml-dsa/src/native/keccak_lanes.rs"]
mod lanes;

pub(crate) use lanes::WIDTH;
use lanes::permute;
#[cfg(not(target_feature = "avx2"))]
use wide::u64x2 as Word;
#[cfg(target_feature = "avx2")]
use wide::u64x4 as Word;

const STATE_LANES: usize = 25;
const RATE_LANES: usize = 17;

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
