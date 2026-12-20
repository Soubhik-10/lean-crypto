//! FIPS 205 §11.1. SHAKE uses the full 32-byte address, including reserved zeros.

use shake::{ExtendableOutput, Shake256, Update};

#[derive(Clone, Copy)]
pub(super) struct Address([u8; 32]);

impl Address {
    #[cfg(all(test, target_arch = "x86_64"))]
    pub(super) const fn to_bytes(self) -> [u8; 32] {
        self.0
    }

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
    #[cfg(all(test, target_arch = "x86_64"))] pub(super) [u8; N],
);

impl<const N: usize> Hashes<N> {
    pub(super) fn new(pk_seed: &[u8]) -> Self {
        Self(
            Shake256::default().chain(pk_seed),
            #[cfg(all(test, target_arch = "x86_64"))]
            pk_seed.try_into().expect("public seed width"),
        )
    }

    pub(super) fn start(&self, addr: Address) -> Shake256 {
        self.0.clone().chain(addr.0)
    }

    pub(super) fn node(&self, addr: Address, value: &[u8]) -> [u8; N] {
        finish(self.start(addr).chain(value))
    }

    pub(super) fn parent(&self, addr: Address, left: &[u8], right: &[u8]) -> [u8; N] {
        finish(self.start(addr).chain(left).chain(right))
    }
}
