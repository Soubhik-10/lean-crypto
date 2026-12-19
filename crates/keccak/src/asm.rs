//! Keccak-256 through the established assembly absorb routine.

const RATE: usize = 136;

#[inline(always)]
pub(crate) fn hash(input: &[u8]) -> [u8; 32] {
    let mut state = [0u64; 25];
    let remaining = if input.len() >= RATE {
        sha3_asm::sha3_absorb(&mut state, input, RATE)
    } else {
        input.len()
    };
    let mut block = [0u8; RATE];
    block[..remaining].copy_from_slice(&input[input.len() - remaining..]);
    block[remaining] = 0x01;
    block[RATE - 1] |= 0x80;

    let remaining = sha3_asm::sha3_absorb(&mut state, &block, RATE);
    debug_assert_eq!(remaining, 0);

    // Absorb returns the canonical lane representation. The first 32 output
    // bytes fit in this rate block, so squeezing needs no further permutation.
    let mut output = [0u8; 32];
    for (bytes, lane) in output.chunks_exact_mut(8).zip(&state) {
        bytes.copy_from_slice(&lane.to_le_bytes());
    }
    output
}
