//! Allocation-free FIPS 202 SHAKE, using the portable 24-round permutation.
//!
//! SHAKE's suffix is `0x1f`, distinct from Ethereum Keccak's `0x01`.
//! Owned states and cursors are cleared on drop, including consumed absorbers.

#![no_std]
#![forbid(unsafe_code)]

mod scalar;

use core::fmt;
pub use digest::{ExtendableOutput, Update, XofReader};
use zeroize::{Zeroize, ZeroizeOnDrop};

/// SHAKE128 (168-byte rate).
pub type Shake128 = Shake<168>;
/// SHAKE256 (136-byte rate).
pub type Shake256 = Shake<136>;
/// SHAKE128 output stream.
pub type Shake128Reader = ShakeReader<168>;
/// SHAKE256 output stream.
pub type Shake256Reader = ShakeReader<136>;

/// Incremental SHAKE absorber; only the FIPS 202 rates are supported.
#[derive(Clone)]
pub struct Shake<const RATE: usize> {
    state: [u64; 25],
    pos: usize,
}

impl<const RATE: usize> Default for Shake<RATE> {
    fn default() -> Self {
        const { assert!(RATE == 168 || RATE == 136) };
        Self {
            state: [0; 25],
            pos: 0,
        }
    }
}

impl<const RATE: usize> Update for Shake<RATE> {
    fn update(&mut self, mut data: &[u8]) {
        while !data.is_empty() {
            let take = data.len().min(RATE - self.pos);
            let (block, rest) = data.split_at(take);
            let mut offset = 0;
            while offset < block.len() {
                if self.pos.is_multiple_of(8) && block.len() - offset >= 8 {
                    self.state[self.pos / 8] ^= u64::from_le_bytes(
                        block[offset..offset + 8].try_into().expect("eight bytes"),
                    );
                    self.pos += 8;
                    offset += 8;
                } else {
                    self.state[self.pos / 8] ^= u64::from(block[offset]) << (8 * (self.pos % 8));
                    self.pos += 1;
                    offset += 1;
                }
            }
            if self.pos == RATE {
                scalar::permute(&mut self.state);
                self.pos = 0;
            }
            data = rest;
        }
    }
}

impl<const RATE: usize> ExtendableOutput for Shake<RATE> {
    type Reader = ShakeReader<RATE>;

    fn finalize_xof(mut self) -> Self::Reader {
        self.state[self.pos / 8] ^= 0x1f << (8 * (self.pos % 8));
        self.state[RATE / 8 - 1] ^= 1 << 63;
        // Defer the permutation until a nonempty read; zero reads do not advance.
        ShakeReader {
            state: self.state,
            pos: RATE,
        }
    }
}

/// Cloneable SHAKE output stream supporting repeated reads.
#[derive(Clone)]
pub struct ShakeReader<const RATE: usize> {
    state: [u64; 25],
    pos: usize,
}

impl<const RATE: usize> XofReader for ShakeReader<RATE> {
    fn read(&mut self, mut output: &mut [u8]) {
        while !output.is_empty() {
            if self.pos == RATE {
                scalar::permute(&mut self.state);
                self.pos = 0;
            }
            let take = output.len().min(RATE - self.pos);
            let (block, rest) = output.split_at_mut(take);
            let mut offset = 0;
            while offset < block.len() {
                if self.pos.is_multiple_of(8) && block.len() - offset >= 8 {
                    block[offset..offset + 8]
                        .copy_from_slice(&self.state[self.pos / 8].to_le_bytes());
                    self.pos += 8;
                    offset += 8;
                } else {
                    block[offset] = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
                    self.pos += 1;
                    offset += 1;
                }
            }
            output = rest;
        }
    }
}

macro_rules! state_impls {
    ($name:ident) => {
        impl<const RATE: usize> Drop for $name<RATE> {
            fn drop(&mut self) {
                self.state.zeroize();
                self.pos.zeroize();
            }
        }
        impl<const RATE: usize> ZeroizeOnDrop for $name<RATE> {}
        impl<const RATE: usize> fmt::Debug for $name<RATE> {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_struct(stringify!($name)).finish_non_exhaustive()
            }
        }
    };
}
state_impls!(Shake);
state_impls!(ShakeReader);
