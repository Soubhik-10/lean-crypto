//! WOTS+ with w = 16. Stream chain endpoints directly into the public-key hash.

use super::hash::{Address, Hashes, finish};
use shake::{ExtendableOutput, Update};

#[cfg(all(test, target_arch = "x86_64", target_feature = "sse2"))]
#[path = "wots_experiment.rs"]
mod experiment;

const WOTS_HASH: u32 = 0;
const WOTS_PK: u32 = 1;
const WOTS_PRF: u32 = 5;
const MAX_CHAINS: usize = 2 * 32 + 3;

// Two base-16 digits per message byte, then three big-endian checksum digits.
pub(super) fn digits(msg: &[u8]) -> [u8; MAX_CHAINS] {
    let mut out = [0; MAX_CHAINS];
    let mut checksum = 0u16;
    for (i, &byte) in msg.iter().enumerate() {
        let (hi, lo) = (byte >> 4, byte & 15);
        out[2 * i] = hi;
        out[2 * i + 1] = lo;
        checksum += u16::from(30 - hi - lo);
    }
    let end = 2 * msg.len();
    out[end] = (checksum >> 8) as u8;
    out[end + 1] = (checksum >> 4) as u8 & 15;
    out[end + 2] = checksum as u8 & 15;
    out
}

impl<const N: usize> Hashes<N> {
    fn walk(&self, addr: Address, chain: usize, steps: core::ops::Range<u8>, value: &mut [u8; N]) {
        for step in steps {
            let mut hash = self.start(addr.position(chain, step.into()));
            hash.update(value);
            hash.finalize_xof_into(value);
        }
    }

    pub(super) fn wots_leaf(
        &self,
        addr: Address,
        key: usize,
        sk_seed: &[u8],
        mut sign: Option<(&[u8], &mut [u8])>,
    ) -> [u8; N] {
        #[cfg(all(test, target_arch = "x86_64", target_feature = "sse2"))]
        let profile =
            matches!(experiment::mode(), experiment::Mode::Profile).then(experiment::start_profile);
        let prf = addr.domain(WOTS_PRF, key);
        let hash = addr.domain(WOTS_HASH, key);
        let mut ends = self.start(addr.domain(WOTS_PK, key));
        let chains = 2 * N + 3;
        #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
        let tail = 0;
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        let tail = {
            use core::array;
            use lean_keccak_lanes::WIDTH;
            use zeroize::Zeroizing;

            let tail = chains / WIDTH * WIDTH;
            #[cfg(test)]
            let tail = if matches!(experiment::mode(), experiment::Mode::Scalar) {
                0
            } else {
                tail
            };
            for start in (0..tail).step_by(WIDTH) {
                let mut values = Zeroizing::new([[0u8; N]; WIDTH]);
                for value in values.iter_mut() {
                    value.copy_from_slice(sk_seed);
                }
                self.short_nodes(array::from_fn(|i| prf.position(start + i, 0)), &mut values);
                for step in 0..=15 {
                    if let Some((lengths, signature)) = &mut sign {
                        for (i, value) in values.iter().enumerate() {
                            let chain = start + i;
                            if step == usize::from(lengths[chain]) {
                                signature[chain * N..][..N].copy_from_slice(value);
                            }
                        }
                    }
                    if step < 15 {
                        self.short_nodes(
                            array::from_fn(|i| hash.position(start + i, step)),
                            &mut values,
                        );
                    }
                }
                for value in values.iter() {
                    ends.update(value);
                }
            }
            tail
        };
        for i in tail..chains {
            let mut value = self.node(prf.position(i, 0), sk_seed);
            // Each chain runs all 15 steps, saving the requested intermediate
            // value only for the leaf selected by the message digest.
            let mut start = 0;
            if let Some((digits, sig)) = &mut sign {
                start = digits[i];
                self.walk(hash, i, 0..start, &mut value);
                sig[i * N..][..N].copy_from_slice(&value);
            }
            self.walk(hash, i, start..15, &mut value);
            ends.update(&value);
        }
        #[cfg(all(test, target_arch = "x86_64", target_feature = "sse2"))]
        {
            experiment::finish_profile(profile, finish(ends))
        }
        #[cfg(not(all(test, target_arch = "x86_64", target_feature = "sse2")))]
        {
            finish(ends)
        }
    }

    /// The cached top tree supplies its leaf root. Only produce the requested
    /// chain intermediates, stopping each SIMD batch at its largest public digit.
    pub(super) fn wots_sign(
        &self,
        addr: Address,
        key: usize,
        sk_seed: &[u8],
        lengths: &[u8],
        signature: &mut [u8],
    ) {
        let prf = addr.domain(WOTS_PRF, key);
        let hash = addr.domain(WOTS_HASH, key);
        let chains = 2 * N + 3;
        #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
        let tail = 0;
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        let tail = {
            use core::array;
            use lean_keccak_lanes::WIDTH;
            use zeroize::Zeroizing;
            let tail = chains / WIDTH * WIDTH;
            for start in (0..tail).step_by(WIDTH) {
                let mut values = Zeroizing::new([[0; N]; WIDTH]);
                for value in values.iter_mut() {
                    value.copy_from_slice(sk_seed);
                }
                self.short_nodes(array::from_fn(|i| prf.position(start + i, 0)), &mut values);
                let last = *lengths[start..start + WIDTH].iter().max().unwrap();
                for step in 0..=last {
                    for (i, value) in values.iter().enumerate() {
                        if lengths[start + i] == step {
                            signature[(start + i) * N..][..N].copy_from_slice(value);
                        }
                    }
                    if step < last {
                        self.short_nodes(
                            array::from_fn(|i| hash.position(start + i, step.into())),
                            &mut values,
                        );
                    }
                }
            }
            tail
        };
        for i in tail..chains {
            let mut value = zeroize::Zeroizing::new(self.node(prf.position(i, 0), sk_seed));
            self.walk(hash, i, 0..lengths[i], &mut value);
            signature[i * N..][..N].copy_from_slice(&*value);
        }
    }

    pub(super) fn wots_recover(
        &self,
        addr: Address,
        key: usize,
        msg: &[u8; N],
        signature: &[u8],
    ) -> [u8; N] {
        let chains = signature.as_chunks::<N>().0;
        let lengths = digits(msg);
        let hash = addr.domain(WOTS_HASH, key);
        let mut ends = self.start(addr.domain(WOTS_PK, key));
        #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
        let tail = 0;
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        let tail = {
            use lean_keccak_lanes::WIDTH;

            // Work on 16 public digits at a time. Refill completed lanes from
            // the same window, then absorb its endpoints in signature order.
            const WINDOW: usize = 16;
            let windows = chains.as_chunks::<WINDOW>().0;
            for (window, mut nodes) in windows.iter().copied().enumerate() {
                let start = window * WINDOW;
                let mut steps = lengths.as_chunks::<WINDOW>().0[window];
                let mut active = [0; WIDTH];
                let mut count = 0;
                for i in 0..WINDOW {
                    if steps[i] == 15 {
                        continue;
                    }
                    active[count] = i;
                    count += 1;
                    while count == WIDTH {
                        let mut values = active.map(|j| nodes[j]);
                        self.short_nodes(
                            active.map(|j| hash.position(start + j, steps[j].into())),
                            &mut values,
                        );
                        count = 0;
                        for (j, value) in active.into_iter().zip(values) {
                            nodes[j] = value;
                            steps[j] += 1;
                            if steps[j] < 15 {
                                active[count] = j;
                                count += 1;
                            }
                        }
                    }
                }
                for &j in &active[..count] {
                    self.walk(hash, start + j, steps[j]..15, &mut nodes[j]);
                }
                ends.update(nodes.as_flattened());
            }
            windows.len() * WINDOW // The three checksum chains use the scalar path.
        };
        for (i, mut value) in chains.iter().copied().enumerate().skip(tail) {
            self.walk(hash, i, lengths[i]..15, &mut value);
            ends.update(&value);
        }
        finish(ends)
    }
}
