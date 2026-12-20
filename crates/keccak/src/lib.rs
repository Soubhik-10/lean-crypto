//! Experimental allocation-free Keccak-256 backends.
//!
//! These functions use Ethereum's Keccak padding and the complete 24-round
//! permutation. The optional `asm` feature exposes the assembly comparison.

#![no_std]
#![deny(unsafe_code)]

#[cfg(feature = "asm")]
mod asm;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[path = "../../sphincs/src/hash/avx512.rs"]
#[allow(unsafe_code)]
mod avx512_4;
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
mod batch;
mod scalar;

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
cpufeatures::new!(avx512_available, "avx2", "avx512f", "avx512vl");

/// Sponge rate in bytes for Keccak-256.
pub const RATE: usize = 136;

/// Keccak-256 using the scalar Rust permutation.
#[inline(always)]
pub fn keccak256(input: impl AsRef<[u8]>) -> [u8; 32] {
    hash_with(input.as_ref(), scalar::permute)
}

/// Keccak-256 using the assembly backend.
#[cfg(feature = "asm")]
#[inline(always)]
pub fn keccak256_asm(input: impl AsRef<[u8]>) -> [u8; 32] {
    asm::hash(input.as_ref())
}

/// Number of independent messages hashed in one SIMD batch.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
pub const BATCH_WIDTH: usize = 4;

/// Whether the short-input batch dispatcher selects the AVX-512 kernel.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline(always)]
pub fn batch_uses_avx512() -> bool {
    avx512_available::get()
}

/// Hashes independent short messages, each shorter than 136 bytes.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline(always)]
#[allow(unsafe_code)]
pub fn keccak256_batch<const N: usize>(inputs: [[u8; N]; BATCH_WIDTH]) -> [[u8; 32]; BATCH_WIDTH] {
    if batch_uses_avx512() {
        // SAFETY: cpufeatures checks CPU support and the OS register-save state
        // for every target feature required by this entry point.
        unsafe { avx512_4::hash(inputs) }
    } else {
        keccak256_batch_portable(inputs)
    }
}

/// Hashes four messages with the portable SIMD implementation.
#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[inline(always)]
pub fn keccak256_batch_portable<const N: usize>(
    inputs: [[u8; N]; BATCH_WIDTH],
) -> [[u8; 32]; BATCH_WIDTH] {
    let mut output = [[0u8; 32]; BATCH_WIDTH];
    let mut start = 0;
    while start < BATCH_WIDTH {
        let group = core::array::from_fn(|i| inputs[start + i]);
        let hashes = batch::hash(group);
        output[start..start + batch::WIDTH].copy_from_slice(&hashes);
        start += batch::WIDTH;
    }
    output
}

#[inline(always)]
fn hash_with(input: &[u8], permute: impl Fn(&mut [u64; 25])) -> [u8; 32] {
    let mut state = [0u64; 25];
    let mut blocks = input.chunks_exact(RATE);
    for block in &mut blocks {
        for (lane, bytes) in state.iter_mut().zip(block.as_chunks::<8>().0) {
            *lane ^= u64::from_le_bytes(*bytes);
        }
        permute(&mut state);
    }
    let tail = blocks.remainder();
    for (lane, bytes) in state.iter_mut().zip(tail.as_chunks::<8>().0) {
        *lane ^= u64::from_le_bytes(*bytes);
    }
    let at = tail.len() / 8;
    let mut last = [0u8; 8];
    last[..tail.len() % 8].copy_from_slice(tail.as_chunks::<8>().1);
    last[tail.len() % 8] = 1;
    state[at] ^= u64::from_le_bytes(last);
    state[16] ^= 1 << 63;
    permute(&mut state);
    let mut output = [0; 32];
    for (bytes, lane) in output.as_chunks_mut::<8>().0.iter_mut().zip(state) {
        *bytes = lane.to_le_bytes();
    }
    output
}
