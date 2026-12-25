//! Allocation-free SHA-384 and SHA-512 (FIPS 180-4).

#[cfg(feature = "p384")]
use sha2::digest::consts::U48;
#[cfg(feature = "p521")]
use sha2::digest::consts::U64;
use sha2::digest::{
    FixedOutput, HashMarker, Output, OutputSizeUser, Update, block_api::BlockSizeUser, consts::U128,
};
use zeroize::{Zeroize, Zeroizing};

#[derive(Clone)]
struct State {
    words: [u64; 8],
    buffer: [u8; 128],
    used: usize,
    bytes: u128,
}

impl Drop for State {
    fn drop(&mut self) {
        self.words.zeroize();
        self.buffer.zeroize();
        self.used.zeroize();
        self.bytes.zeroize();
    }
}

impl State {
    const fn new(words: [u64; 8]) -> Self {
        Self {
            words,
            buffer: [0; 128],
            used: 0,
            bytes: 0,
        }
    }

    fn update(&mut self, mut input: &[u8]) {
        self.bytes = self.bytes.wrapping_add(input.len() as u128);
        if self.used != 0 {
            let take = input.len().min(128 - self.used);
            self.buffer[self.used..self.used + take].copy_from_slice(&input[..take]);
            self.used += take;
            input = &input[take..];
            if self.used < 128 {
                return;
            }
            compress(&mut self.words, &self.buffer);
            self.used = 0;
        }
        while input.len() >= 128 {
            compress(
                &mut self.words,
                input[..128].try_into().expect("block length"),
            );
            input = &input[128..];
        }
        self.buffer[..input.len()].copy_from_slice(input);
        self.used = input.len();
    }

    fn finish(&mut self, out: &mut [u8]) {
        self.buffer[self.used] = 0x80;
        self.buffer[self.used + 1..].fill(0);
        if self.used >= 112 {
            compress(&mut self.words, &self.buffer);
            self.buffer.fill(0);
        }
        self.buffer[112..].copy_from_slice(&self.bytes.wrapping_mul(8).to_be_bytes());
        compress(&mut self.words, &self.buffer);
        for (chunk, word) in out.as_chunks_mut::<8>().0.iter_mut().zip(self.words.iter()) {
            chunk.copy_from_slice(&word.to_be_bytes());
        }
    }
}

macro_rules! hash {
    ($name:ident, $size:ty, $iv:expr) => {
        #[derive(Clone)]
        pub(crate) struct $name(State);
        impl Default for $name {
            fn default() -> Self {
                Self(State::new($iv))
            }
        }
        impl core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                f.debug_struct(stringify!($name)).finish_non_exhaustive()
            }
        }
        impl HashMarker for $name {}
        impl OutputSizeUser for $name {
            type OutputSize = $size;
        }
        impl BlockSizeUser for $name {
            type BlockSize = U128;
        }
        impl Update for $name {
            fn update(&mut self, data: &[u8]) {
                self.0.update(data);
            }
        }
        impl FixedOutput for $name {
            fn finalize_into(mut self, out: &mut Output<Self>) {
                self.0.finish(out);
            }
        }
    };
}

#[cfg(feature = "p384")]
hash!(
    Sha384,
    U48,
    [
        0xcbbb9d5dc1059ed8,
        0x629a292a367cd507,
        0x9159015a3070dd17,
        0x152fecd8f70e5939,
        0x67332667ffc00b31,
        0x8eb44a8768581511,
        0xdb0c2e0d64f98fa7,
        0x47b5481dbefa4fa4
    ]
);
#[cfg(feature = "p521")]
hash!(
    Sha512,
    U64,
    [
        0x6a09e667f3bcc908,
        0xbb67ae8584caa73b,
        0x3c6ef372fe94f82b,
        0xa54ff53a5f1d36f1,
        0x510e527fade682d1,
        0x9b05688c2b3e6c1f,
        0x1f83d9abfb41bd6b,
        0x5be0cd19137e2179
    ]
);

fn compress(state: &mut [u64; 8], block: &[u8; 128]) {
    let mut w = Zeroizing::new([0u64; 16]);
    for (word, bytes) in w.iter_mut().zip(block.as_chunks::<8>().0) {
        *word = u64::from_be_bytes(*bytes);
    }
    let mut v = Zeroizing::new(*state);
    for (i, k) in K.iter().enumerate() {
        let j = i & 15;
        if i >= 16 {
            w[j] = w[j]
                .wrapping_add(small0(w[(i + 1) & 15]))
                .wrapping_add(w[(i + 9) & 15])
                .wrapping_add(small1(w[(i + 14) & 15]));
        }
        let t = Zeroizing::new([
            v[7].wrapping_add(big1(v[4]))
                .wrapping_add((v[4] & v[5]) ^ (!v[4] & v[6]))
                .wrapping_add(*k)
                .wrapping_add(w[j]),
            big0(v[0]).wrapping_add((v[0] & v[1]) ^ (v[0] & v[2]) ^ (v[1] & v[2])),
        ]);
        v[7] = v[6];
        v[6] = v[5];
        v[5] = v[4];
        v[4] = v[3].wrapping_add(t[0]);
        v[3] = v[2];
        v[2] = v[1];
        v[1] = v[0];
        v[0] = t[0].wrapping_add(t[1]);
    }
    for (word, value) in state.iter_mut().zip(v.iter()) {
        *word = word.wrapping_add(*value);
    }
}

const fn small0(x: u64) -> u64 {
    x.rotate_right(1) ^ x.rotate_right(8) ^ (x >> 7)
}
const fn small1(x: u64) -> u64 {
    x.rotate_right(19) ^ x.rotate_right(61) ^ (x >> 6)
}
const fn big0(x: u64) -> u64 {
    x.rotate_right(28) ^ x.rotate_right(34) ^ x.rotate_right(39)
}
const fn big1(x: u64) -> u64 {
    x.rotate_right(14) ^ x.rotate_right(18) ^ x.rotate_right(41)
}

const K: [u64; 80] = [
    0x428a2f98d728ae22,
    0x7137449123ef65cd,
    0xb5c0fbcfec4d3b2f,
    0xe9b5dba58189dbbc,
    0x3956c25bf348b538,
    0x59f111f1b605d019,
    0x923f82a4af194f9b,
    0xab1c5ed5da6d8118,
    0xd807aa98a3030242,
    0x12835b0145706fbe,
    0x243185be4ee4b28c,
    0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f,
    0x80deb1fe3b1696b1,
    0x9bdc06a725c71235,
    0xc19bf174cf692694,
    0xe49b69c19ef14ad2,
    0xefbe4786384f25e3,
    0x0fc19dc68b8cd5b5,
    0x240ca1cc77ac9c65,
    0x2de92c6f592b0275,
    0x4a7484aa6ea6e483,
    0x5cb0a9dcbd41fbd4,
    0x76f988da831153b5,
    0x983e5152ee66dfab,
    0xa831c66d2db43210,
    0xb00327c898fb213f,
    0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2,
    0xd5a79147930aa725,
    0x06ca6351e003826f,
    0x142929670a0e6e70,
    0x27b70a8546d22ffc,
    0x2e1b21385c26c926,
    0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df,
    0x650a73548baf63de,
    0x766a0abb3c77b2a8,
    0x81c2c92e47edaee6,
    0x92722c851482353b,
    0xa2bfe8a14cf10364,
    0xa81a664bbc423001,
    0xc24b8b70d0f89791,
    0xc76c51a30654be30,
    0xd192e819d6ef5218,
    0xd69906245565a910,
    0xf40e35855771202a,
    0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8,
    0x1e376c085141ab53,
    0x2748774cdf8eeb99,
    0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63,
    0x4ed8aa4ae3418acb,
    0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc,
    0x78a5636f43172f60,
    0x84c87814a1f0ab72,
    0x8cc702081a6439ec,
    0x90befffa23631e28,
    0xa4506cebde82bde9,
    0xbef9a3f7b2c67915,
    0xc67178f2e372532b,
    0xca273eceea26619c,
    0xd186b8c721c0c207,
    0xeada7dd6cde0eb1e,
    0xf57d4f7fee6ed178,
    0x06f067aa72176fba,
    0x0a637dc5a2c898a6,
    0x113f9804bef90dae,
    0x1b710b35131c471b,
    0x28db77f523047d84,
    0x32caab7b40c72493,
    0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6,
    0x597f299cfc657e2a,
    0x5fcb6fab3ad6faec,
    0x6c44198c4a475817,
];

#[cfg(test)]
mod tests {
    #[test]
    fn published_vectors_and_incremental_padding_match_reference() {
        use super::*;
        use hex_literal::hex;
        use sha2::Digest;

        macro_rules! check {
            ($native:ty, $reference:ty, $empty:expr, $abc:expr, $million:expr) => {{
                assert_eq!(<$native>::digest([]).as_slice(), $empty);
                assert_eq!(<$native>::digest(b"abc").as_slice(), $abc);
                let mut million = <$native>::default();
                for _ in 0..1000 {
                    Digest::update(&mut million, [b'a'; 1000]);
                }
                assert_eq!(million.finalize().as_slice(), $million);
                let input: [u8; 4097] = core::array::from_fn(|i| i as u8);
                for len in [0, 1, 111, 112, 127, 128, 129, 255, 256, 4097] {
                    let expected = <$reference>::digest(&input[..len]);
                    assert_eq!(<$native>::digest(&input[..len]), expected);
                    for split in 0..=len.min(256) {
                        let mut hash = <$native>::default();
                        Digest::update(&mut hash, &input[..split]);
                        Digest::update(&mut hash, []);
                        Digest::update(&mut hash, &input[split..len]);
                        assert_eq!(hash.finalize(), expected, "length {len}, split {split}");
                    }
                    let mut hash = <$native>::default();
                    for byte in &input[..len] {
                        Digest::update(&mut hash, [*byte]);
                    }
                    assert_eq!(hash.finalize(), expected);
                }
            }};
        }
        // Standard empty digests and RFC 6234 section 8.5 abc/million-a vectors.
        #[cfg(feature = "p384")]
        check!(
            Sha384,
            sha2::Sha384,
            hex!(
                "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da274edebfe76f65fbd51ad2f14898b95b"
            ),
            hex!(
                "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
            ),
            hex!(
                "9d0e1809716474cb086e834e310a4a1ced149e9c00f248527972cec5704c2a5b07b8b3dc38ecc4ebae97ddd87f3d8985"
            )
        );
        #[cfg(feature = "p521")]
        check!(
            Sha512,
            sha2::Sha512,
            hex!(
                "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
            ),
            hex!(
                "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
            ),
            hex!(
                "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973ebde0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"
            )
        );
    }

    #[test]
    fn padding_encodes_all_128_length_bits() {
        let mut state = super::State::new([0; 8]);
        state.bytes = (1u128 << 64) + 127;
        state.update(&[0]);
        state.finish(&mut [0; 64]);
        assert_eq!(&state.buffer[112..], &((1u128 << 67) + 1024).to_be_bytes());
        state.bytes = u128::MAX;
        state.finish(&mut [0; 64]);
        assert_eq!(
            &state.buffer[112..],
            &u128::MAX.wrapping_mul(8).to_be_bytes()
        );
    }
}
