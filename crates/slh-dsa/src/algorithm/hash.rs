//! FIPS 205 §11.1. SHAKE uses the full 32-byte address, including reserved zeros.

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
use lean_keccak_lanes::{WIDTH, Word, permute};
#[cfg(feature = "shared-shake")]
use lean_shake::{ExtendableOutput, Shake256, Update};
#[cfg(not(feature = "shared-shake"))]
use shake::{ExtendableOutput, Shake256, Update};

#[derive(Clone, Copy)]
pub(super) struct Address([u8; 32]);

impl Address {
    pub(super) fn new(layer: usize, tree: u64) -> Self {
        let mut bytes = [0; 32];
        bytes[..4].copy_from_slice(&(layer as u32).to_be_bytes());
        // At most 64 of the 96 tree address bits are used by these parameter sets.
        bytes[8..16].copy_from_slice(&tree.to_be_bytes());
        Self(bytes)
    }

    pub(super) fn domain(mut self, kind: u32, key_pair: usize) -> Self {
        self.0[16..20].copy_from_slice(&kind.to_be_bytes());
        self.0[20..24].copy_from_slice(&(key_pair as u32).to_be_bytes());
        self.0[24..].fill(0);
        self
    }

    pub(super) fn position(mut self, height_or_chain: usize, index_or_step: usize) -> Self {
        self.0[24..28].copy_from_slice(&(height_or_chain as u32).to_be_bytes());
        self.0[28..].copy_from_slice(&(index_or_step as u32).to_be_bytes());
        self
    }
}

// PRF_msg and H_msg have different prefixes, followed by the same pure-mode framing.
pub(super) fn message(first: &[u8], second: &[u8], msg: &[u8], ctx: &[u8], out: &mut [u8]) {
    let mut hash = Shake256::default();
    hash.update(first);
    hash.update(second);
    hash.update(&[0, ctx.len() as u8]);
    hash.update(ctx);
    hash.update(msg);
    hash.finalize_xof_into(out);
}

pub(super) fn finish<const N: usize>(hash: Shake256) -> [u8; N] {
    let mut out = [0; N];
    hash.finalize_xof_into(&mut out);
    out
}

// Every tweakable hash starts with the same public seed.
pub(super) struct Hashes<const N: usize>(
    Shake256,
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))] [u8; N],
);

impl<const N: usize> Hashes<N> {
    pub(super) fn new(pk_seed: &[u8]) -> Self {
        Self(
            Shake256::default().chain(pk_seed),
            #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
            pk_seed.try_into().expect("public seed width"),
        )
    }

    pub(super) fn start(&self, addr: Address) -> Shake256 {
        self.0.clone().chain(addr.0)
    }

    pub(super) fn node(&self, addr: Address, value: &[u8]) -> [u8; N] {
        finish(self.start(addr).chain(value))
    }

    // PK.seed || ADRS || value [|| right] fits one SHAKE256 rate block.
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    #[inline(never)] // Share the one-input kernel across WOTS+ and FORS.
    pub(super) fn short_nodes(&self, addresses: [Address; WIDTH], values: &mut [[u8; N]; WIDTH]) {
        self.short_hashes(addresses, values, None);
    }

    // Keep the signer's single-input hashes free of the extra child check.
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    #[inline(always)]
    pub(super) fn short_hashes(
        &self,
        addresses: [Address; WIDTH],
        values: &mut [[u8; N]; WIDTH],
        right: Option<&[[u8; N]; WIDTH]>,
    ) {
        use core::array;
        use zeroize::Zeroize;

        const { assert!(N == 16 || N == 32) };
        let mut state = [Word::new([0; WIDTH]); 25];
        let words = N / 8;
        for (slot, bytes) in state.iter_mut().zip(self.1.as_chunks::<8>().0) {
            *slot = Word::new([u64::from_le_bytes(*bytes); WIDTH]);
        }
        for i in 0..4 {
            state[words + i] = Word::new(array::from_fn(|lane| {
                u64::from_le_bytes(addresses[lane].0.as_chunks::<8>().0[i])
            }));
        }
        let pack = |input: &[[u8; N]; WIDTH], i: usize| {
            Word::new(array::from_fn(|lane| {
                u64::from_le_bytes(input[lane].as_chunks::<8>().0[i])
            }))
        };
        for i in 0..words {
            state[words + 4 + i] = pack(values, i);
        }
        let mut suffix = 2 * words + 4;
        if let Some(right) = right {
            for i in 0..words {
                state[suffix + i] = pack(right, i);
            }
            suffix += words;
        }
        // At N=32 the parent suffix and final bit share the last rate word.
        if suffix == 16 {
            state[16] = Word::new([(1 << 63) | 0x1f; WIDTH]);
        } else {
            state[suffix] = Word::new([0x1f; WIDTH]);
            state[16] = Word::new([1 << 63; WIDTH]);
        }
        permute(&mut state);
        for (word, packed) in state[..words].iter().enumerate() {
            let mut lanes = packed.to_array();
            for (dst, output) in values.iter_mut().zip(lanes.iter()) {
                dst.as_chunks_mut::<8>().0[word] = output.to_le_bytes();
            }
            lanes.zeroize();
        }
        bytemuck::cast_slice_mut::<Word, u64>(&mut state).zeroize();
    }

    pub(super) fn parent(&self, addr: Address, left: &[u8], right: &[u8]) -> [u8; N] {
        finish(self.start(addr).chain(left).chain(right))
    }
}
