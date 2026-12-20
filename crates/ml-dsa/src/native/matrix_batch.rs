//! Bounded SHAKE128 streams for the public FIPS 204 matrix.

use super::keccak_lanes::{WIDTH, Word, permute};
use super::polynomial::{N, Poly, Q};
const RATE: usize = 168;
pub(super) fn expand<const K: usize, const L: usize>(rho: &[u8; 32], matrix: &mut [[Poly; L]; K]) {
    for start in (0..K * L).step_by(WIDTH) {
        let width = WIDTH.min(K * L - start);
        let mut state = [Word::new([0; WIDTH]); 25];
        for (word, bytes) in state.iter_mut().zip(rho.as_chunks::<8>().0) {
            *word = Word::new([u64::from_le_bytes(*bytes); WIDTH]);
        }
        // Absorb column then row and the SHAKE domain suffix after the seed.
        state[4] = Word::new(core::array::from_fn(|lane| {
            let index = start + lane;
            let (row, col) = (index / L, index % L);
            u64::from_le_bytes([col as u8, row as u8, 0x1f, 0, 0, 0, 0, 0])
        }));
        state[RATE / 8 - 1] = Word::new([1 << 63; WIDTH]);
        // Unused lanes start finished. A lane that fills early never writes again.
        let mut counts = [N; WIDTH];
        counts[..width].fill(0);
        loop {
            permute(&mut state);
            let mut blocks = [[0; RATE]; WIDTH];
            for (j, word) in state[..RATE / 8].iter().enumerate() {
                for (block, value) in blocks.iter_mut().zip(word.to_array()) {
                    block[j * 8..(j + 1) * 8].copy_from_slice(&value.to_le_bytes());
                }
            }

            for (lane, (block, count)) in blocks.iter().zip(&mut counts).take(width).enumerate() {
                let index = start + lane;
                fill(&mut matrix[index / L][index % L], count, block);
            }
            if counts.iter().all(|&count| count == N) {
                break;
            }
        }
    }
}

fn fill(poly: &mut Poly, count: &mut usize, block: &[u8; RATE]) {
    for &[lo, mid, hi] in block.as_chunks::<3>().0 {
        if *count == N {
            break;
        }
        let x = i32::from_le_bytes([lo, mid, hi & 0x7f, 0]);
        if x < Q {
            poly.0[*count] = x;
            *count += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn matches_scalar<const K: usize, const L: usize>() {
        for i in 0..32u8 {
            let rho = core::array::from_fn(|j| i.wrapping_mul(17).wrapping_add(j as u8));
            let mut matrix = [const { [const { Poly::ZERO }; L] }; K];
            expand(&rho, &mut matrix);
            for (i, row) in matrix.iter().enumerate() {
                for (j, poly) in row.iter().enumerate() {
                    assert_eq!(poly.0, Poly::uniform(&rho, i as u8, j as u8).0);
                }
            }
        }
    }

    #[test]
    fn batched_matrix_matches_scalar() {
        matches_scalar::<4, 4>();
        // Four lanes leave a partial final group in the 30-entry matrix.
        matches_scalar::<6, 5>();
    }

    #[test]
    fn uneven_rejection_preserves_independent_cursors() {
        let mut polys = [Poly::ZERO, Poly::ZERO];
        let mut counts = [N - 3, N - 3];
        let mut first = [0xff; RATE];
        first[..6].copy_from_slice(&[27, 0, 0, 42, 0, 0]);
        fill(&mut polys[0], &mut counts[0], &first);
        fill(&mut polys[1], &mut counts[1], &[3; RATE]);
        assert_eq!(counts, [N - 1, N]);

        let completed = polys[1].0;
        let mut second = [0xff; RATE];
        second[..6].copy_from_slice(&[11, 0, 0, 22, 0, 0]);
        fill(&mut polys[0], &mut counts[0], &second);
        fill(&mut polys[1], &mut counts[1], &second);
        assert_eq!(counts, [N, N]);
        assert_eq!(polys[0].0[N - 3..], [27, 42, 11]);
        assert_eq!(polys[1].0, completed);
    }
}
