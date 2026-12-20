//! Pure SLH-DSA with the SHAKE parameter sets of FIPS 205, Table 2.

mod hash;
mod tree;
mod wots;

use hash::{Address, Hashes, finish};
use shake::Update;
use zeroize::Zeroize;

const TREE: u32 = 2;
const FORS_TREE: u32 = 3;
const FORS_ROOTS: u32 = 4;
const FORS_PRF: u32 = 6;

pub(crate) struct Params<const N: usize> {
    layers: usize,
    xmss_height: usize,
    fors_trees: usize,
    fors_height: usize,
}

pub(crate) const SHAKE128S: Params<16> = Params {
    layers: 7,
    xmss_height: 9,
    fors_trees: 14,
    fors_height: 12,
};

pub(crate) const SHAKE256S: Params<32> = Params {
    layers: 8,
    xmss_height: 8,
    fors_trees: 22,
    fors_height: 14,
};

pub(crate) const SHAKE256F: Params<32> = Params {
    layers: 17,
    xmss_height: 4,
    fors_trees: 35,
    fors_height: 9,
};

struct Indices {
    fors: [usize; 35],
    tree: u64,
    leaf: usize,
}

impl Indices {
    const fn ascend(&mut self, height: usize) {
        self.leaf = self.tree as usize & ((1 << height) - 1);
        self.tree >>= height;
    }
}

// Read the low bits of each big-endian field. SHAKE-256f uses all 64 tree bits.
fn index(bytes: &[u8], bits: usize) -> u64 {
    let value = bytes.iter().fold(0u64, |v, &b| (v << 8) | u64::from(b));
    value & (u64::MAX >> (64 - bits))
}

impl<const N: usize> Params<N> {
    const WOTS_BYTES: usize = (2 * N + 3) * N;

    const fn fors_bytes(&self) -> usize {
        self.fors_trees * (self.fors_height + 1) * N
    }

    const fn xmss_bytes(&self) -> usize {
        Self::WOTS_BYTES + self.xmss_height * N
    }

    pub(crate) const fn signature_len(&self) -> usize {
        N + self.fors_bytes() + self.layers * self.xmss_bytes()
    }

    fn indices(&self, r: &[u8], pk: &[u8], msg: &[u8], ctx: &[u8]) -> Indices {
        let tree_bits = (self.layers - 1) * self.xmss_height;
        let md_bytes = (self.fors_trees * self.fors_height).div_ceil(8);
        let tree_bytes = tree_bits.div_ceil(8);
        let size = md_bytes + tree_bytes + self.xmss_height.div_ceil(8);
        let mut digest = [0; 49];
        hash::message(r, pk, msg, ctx, &mut digest[..size]);
        let (md, rest) = digest[..size].split_at(md_bytes);
        let (tree, leaf) = rest.split_at(tree_bytes);

        // base_2b reads high bits first. Retain the tree number in each global
        // FORS index so its authentication path uses the correct addresses.
        let mut fors = [0; 35];
        for (i, slot) in fors[..self.fors_trees].iter_mut().enumerate() {
            let start = i * self.fors_height;
            *slot = (start..start + self.fors_height).fold(i, |v, bit| {
                (v << 1) | usize::from(md[bit / 8] >> (7 - bit % 8) & 1)
            });
        }
        Indices {
            fors,
            tree: index(tree, tree_bits),
            leaf: index(leaf, self.xmss_height) as usize,
        }
    }

    pub(crate) fn public_root(&self, sk_seed: &[u8], pk_seed: &[u8]) -> [u8; N] {
        assert_eq!(sk_seed.len(), N);
        assert_eq!(pk_seed.len(), N);
        let hashes = Hashes::new(pk_seed);
        let addr = Address::new(self.layers - 1, 0);
        hashes.build(addr.domain(TREE, 0), self.xmss_height, 0, &mut [], |i| {
            hashes.wots_leaf(addr, i, sk_seed, None)
        })
    }

    pub(crate) fn sign(
        &self,
        sk: &[u8],
        msg: &[u8],
        ctx: &[u8],
        opt_rand: Option<&[u8]>,
        signature: &mut [u8],
    ) -> bool {
        if ctx.len() > 255 || sk.len() != 4 * N || signature.len() != self.signature_len() {
            return false;
        }
        let (private, pk) = sk.split_at(2 * N);
        let (sk_seed, prf) = private.split_at(N);
        let pk_seed = &pk[..N];
        let random = opt_rand.unwrap_or(pk_seed);
        if random.len() != N {
            return false;
        }
        let (r, rest) = signature.split_at_mut(N);
        let (fors, hypertree) = rest.split_at_mut(self.fors_bytes());
        hash::message(prf, random, msg, ctx, r);
        let mut path = self.indices(r, pk, msg, ctx);
        let hashes = Hashes::<N>::new(pk_seed);

        let addr = Address::new(0, path.tree);
        let tree = addr.domain(FORS_TREE, path.leaf);
        let secret = addr.domain(FORS_PRF, path.leaf);
        let mut roots = hashes.start(addr.domain(FORS_ROOTS, path.leaf));
        for (&target, part) in path
            .fors
            .iter()
            .zip(fors.chunks_exact_mut((1 + self.fors_height) * N))
        {
            let (selected, auth) = part.split_at_mut(N);
            let root = hashes.build(tree, self.fors_height, target, auth, |i| {
                let mut value = hashes.node(secret.position(0, i), sk_seed);
                if i == target {
                    selected.copy_from_slice(&value);
                }
                let leaf = hashes.node(tree.position(0, i), &value);
                value.zeroize();
                leaf
            });
            roots.update(&root);
        }

        let mut node: [u8; N] = finish(roots);
        for (layer, part) in hypertree.chunks_exact_mut(self.xmss_bytes()).enumerate() {
            let (sig, auth) = part.split_at_mut(Self::WOTS_BYTES);
            let addr = Address::new(layer, path.tree);
            let digits = wots::digits(&node);
            node = hashes.build(
                addr.domain(TREE, 0),
                self.xmss_height,
                path.leaf,
                auth,
                |i| {
                    let sign = (i == path.leaf).then_some((digits.as_slice(), &mut *sig));
                    hashes.wots_leaf(addr, i, sk_seed, sign)
                },
            );
            path.ascend(self.xmss_height);
        }
        true
    }

    pub(crate) fn verify(&self, pk: &[u8], msg: &[u8], ctx: &[u8], signature: &[u8]) -> bool {
        if ctx.len() > 255 || pk.len() != 2 * N || signature.len() != self.signature_len() {
            return false;
        }
        let (r, rest) = signature.split_at(N);
        let (fors, hypertree) = rest.split_at(self.fors_bytes());
        let mut path = self.indices(r, pk, msg, ctx);
        let hashes = Hashes::<N>::new(&pk[..N]);

        let addr = Address::new(0, path.tree);
        let tree = addr.domain(FORS_TREE, path.leaf);
        let mut roots = hashes.start(addr.domain(FORS_ROOTS, path.leaf));
        for (&target, part) in path
            .fors
            .iter()
            .zip(fors.chunks_exact((1 + self.fors_height) * N))
        {
            let (selected, auth) = part.split_at(N);
            let leaf = hashes.node(tree.position(0, target), selected);
            roots.update(&hashes.climb(tree, target, leaf, auth));
        }

        let mut node = finish(roots);
        for (layer, part) in hypertree.chunks_exact(self.xmss_bytes()).enumerate() {
            let (sig, auth) = part.split_at(Self::WOTS_BYTES);
            let addr = Address::new(layer, path.tree);
            let leaf = hashes.wots_recover(addr, path.leaf, &node, sig);
            node = hashes.climb(addr.domain(TREE, 0), path.leaf, leaf, auth);
            path.ascend(self.xmss_height);
        }
        node == pk[N..]
    }
}
