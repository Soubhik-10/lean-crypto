//! Four independent Keccak-256 states with native rotations and ternary logic.

use core::arch::x86_64::{
    __m256i, _mm256_loadu_si256, _mm256_or_si256, _mm256_rol_epi64, _mm256_set1_epi64x,
    _mm256_setzero_si256, _mm256_storeu_si256, _mm256_ternarylogic_epi64, _mm256_xor_si256,
};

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

/// Hashes four independent inputs, each shorter than one 136-byte rate block.
///
/// # Safety
///
/// The caller must ensure AVX2, AVX-512F and AVX-512VL are available.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
#[inline]
pub(crate) unsafe fn hash<const N: usize>(inputs: [[u8; N]; 4]) -> [[u8; 32]; 4] {
    const { assert!(N < 136) };

    // SAFETY: The caller supplies the required CPU features. Every vector load
    // reads a complete [u64; 4], and every store writes a complete [u64; 4].
    // These arrays provide 32 bytes and the instructions permit unaligned access.
    unsafe {
        let mut state: [__m256i; 25] = [_mm256_setzero_si256(); 25];
        let mut word = 0;
        while word < N / 8 {
            let lanes = [
                u64::from_le_bytes(inputs[0].as_chunks::<8>().0[word]),
                u64::from_le_bytes(inputs[1].as_chunks::<8>().0[word]),
                u64::from_le_bytes(inputs[2].as_chunks::<8>().0[word]),
                u64::from_le_bytes(inputs[3].as_chunks::<8>().0[word]),
            ];
            state[word] = _mm256_loadu_si256(lanes.as_ptr().cast());
            word += 1;
        }
        let mut partial = [0u64; 4];
        let mut lane = 0;
        while lane < 4 {
            let mut bytes = [0; 8];
            let mut i = 0;
            while i < N % 8 {
                bytes[i] = inputs[lane][N / 8 * 8 + i];
                i += 1;
            }
            bytes[N % 8] = 0x01;
            partial[lane] = u64::from_le_bytes(bytes);
            lane += 1;
        }
        state[N / 8] = _mm256_loadu_si256(partial.as_ptr().cast());
        state[16] = _mm256_or_si256(state[16], _mm256_set1_epi64x(i64::MIN));

        macro_rules! xor5 {
            ($a:expr, $b:expr, $c:expr, $d:expr, $e:expr) => {
                _mm256_ternarylogic_epi64::<0x96>(
                    _mm256_ternarylogic_epi64::<0x96>($a, $b, $c),
                    $d,
                    $e,
                )
            };
        }
        macro_rules! rol {
            ($value:expr, $n:literal) => {
                _mm256_rol_epi64::<$n>($value)
            };
        }
        macro_rules! chi {
            ($a:expr, $b:expr, $c:expr) => {
                _mm256_ternarylogic_epi64::<0xd2>($a, $b, $c)
            };
        }
        macro_rules! round {
            ($constant:expr) => {{
                // 0x96 computes three-way XOR. 0xd2 computes a XOR (!b AND c).
                let c0 = xor5!(state[0], state[5], state[10], state[15], state[20]);
                let c1 = xor5!(state[1], state[6], state[11], state[16], state[21]);
                let c2 = xor5!(state[2], state[7], state[12], state[17], state[22]);
                let c3 = xor5!(state[3], state[8], state[13], state[18], state[23]);
                let c4 = xor5!(state[4], state[9], state[14], state[19], state[24]);
                let d0 = _mm256_xor_si256(c4, rol!(c1, 1));
                let d1 = _mm256_xor_si256(c0, rol!(c2, 1));
                let d2 = _mm256_xor_si256(c1, rol!(c3, 1));
                let d3 = _mm256_xor_si256(c2, rol!(c4, 1));
                let d4 = _mm256_xor_si256(c3, rol!(c0, 1));

                let b0 = _mm256_xor_si256(state[0], d0);
                let b1 = rol!(_mm256_xor_si256(state[6], d1), 44);
                let b2 = rol!(_mm256_xor_si256(state[12], d2), 43);
                let b3 = rol!(_mm256_xor_si256(state[18], d3), 21);
                let b4 = rol!(_mm256_xor_si256(state[24], d4), 14);
                let b5 = rol!(_mm256_xor_si256(state[3], d3), 28);
                let b6 = rol!(_mm256_xor_si256(state[9], d4), 20);
                let b7 = rol!(_mm256_xor_si256(state[10], d0), 3);
                let b8 = rol!(_mm256_xor_si256(state[16], d1), 45);
                let b9 = rol!(_mm256_xor_si256(state[22], d2), 61);
                let b10 = rol!(_mm256_xor_si256(state[1], d1), 1);
                let b11 = rol!(_mm256_xor_si256(state[7], d2), 6);
                let b12 = rol!(_mm256_xor_si256(state[13], d3), 25);
                let b13 = rol!(_mm256_xor_si256(state[19], d4), 8);
                let b14 = rol!(_mm256_xor_si256(state[20], d0), 18);
                let b15 = rol!(_mm256_xor_si256(state[4], d4), 27);
                let b16 = rol!(_mm256_xor_si256(state[5], d0), 36);
                let b17 = rol!(_mm256_xor_si256(state[11], d1), 10);
                let b18 = rol!(_mm256_xor_si256(state[17], d2), 15);
                let b19 = rol!(_mm256_xor_si256(state[23], d3), 56);
                let b20 = rol!(_mm256_xor_si256(state[2], d2), 62);
                let b21 = rol!(_mm256_xor_si256(state[8], d3), 55);
                let b22 = rol!(_mm256_xor_si256(state[14], d4), 39);
                let b23 = rol!(_mm256_xor_si256(state[15], d0), 41);
                let b24 = rol!(_mm256_xor_si256(state[21], d1), 2);

                state = [
                    _mm256_xor_si256(chi!(b0, b1, b2), _mm256_set1_epi64x($constant as i64)),
                    chi!(b1, b2, b3),
                    chi!(b2, b3, b4),
                    chi!(b3, b4, b0),
                    chi!(b4, b0, b1),
                    chi!(b5, b6, b7),
                    chi!(b6, b7, b8),
                    chi!(b7, b8, b9),
                    chi!(b8, b9, b5),
                    chi!(b9, b5, b6),
                    chi!(b10, b11, b12),
                    chi!(b11, b12, b13),
                    chi!(b12, b13, b14),
                    chi!(b13, b14, b10),
                    chi!(b14, b10, b11),
                    chi!(b15, b16, b17),
                    chi!(b16, b17, b18),
                    chi!(b17, b18, b19),
                    chi!(b18, b19, b15),
                    chi!(b19, b15, b16),
                    chi!(b20, b21, b22),
                    chi!(b21, b22, b23),
                    chi!(b22, b23, b24),
                    chi!(b23, b24, b20),
                    chi!(b24, b20, b21),
                ];
            }};
        }

        round!(ROUND_CONSTANTS[0]);
        let mut i = 1;
        while i < 23 {
            round!(ROUND_CONSTANTS[i]);
            i += 1;
        }
        round!(ROUND_CONSTANTS[23]);

        let mut output = [[0; 32]; 4];
        let mut word = 0;
        while word < 4 {
            let mut lanes = [0u64; 4];
            _mm256_storeu_si256(lanes.as_mut_ptr().cast(), state[word]);
            let mut lane = 0;
            while lane < 4 {
                output[lane][word * 8..(word + 1) * 8].copy_from_slice(&lanes[lane].to_le_bytes());
                lane += 1;
            }
            word += 1;
        }
        output
    }
}
