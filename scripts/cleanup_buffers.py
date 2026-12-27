"""Ownership and destructor checks complementing the signing and hashing MIR."""

from pathlib import Path

from cleanup_dsa import exact, reject_changes
from sphincs_parallel import recognize as parallel_signing


def ecdsa(src):
    exact(src["api"], """
        pub(crate) struct Secret<const N:usize>(pub(crate) Uint<N>);
        impl<const N:usize> Drop for Secret<N> {
            fn drop(&mut self) { self.0.zeroize(); }
        }
        impl<const N:usize> fmt::Debug for Secret<N> {
            fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {
                f.write_str("Secret([REDACTED])")
            }
        }""", """
        #[derive(Clone,Copy,Debug)]
        pub struct VerifyingKey {point:crate::point::Point<$limbs>,x:Uint<$limbs>,y:Uint<$limbs>,}
        """, """
        pub struct SigningKey {scalar:Secret<$limbs>,public:VerifyingKey,}
        impl core::fmt::Debug for SigningKey {
            fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result {
                f.debug_struct("SigningKey").field("scalar",&"[REDACTED]").field("public",&self.public).finish()
            }
        }""", """
        pub fn to_bytes(&self)->[u8;SECRET_KEY_BYTES] {
            let mut bytes=[0;SECRET_KEY_BYTES]; self.scalar.0.write_be_bytes(&mut bytes); bytes
        }
        pub const fn verifying_key(&self)->&VerifyingKey {&self.public}""", """
        pub fn key_gen(rng:&mut impl CryptoRng)->SigningKey {
            SigningKey::from_scalar(api::random_scalar(&CURVE,rng))
                .expect("nonzero scalar on a prime-order curve")
        }""")
    for name, size, limbs, digest, nonce, padded in (
        ("p384", 48, 6, 384, 384, 48), ("p521", 66, 9, 512, 576, 72),
    ):
        exact(src[name], f"const SECRET_KEY_BYTES:usize={size};", f"""
            #[cfg(feature="native-sha2")] use crate::sha2::Sha{digest} as CurveHash;
            #[cfg(not(feature="native-sha2"))] use sha2::Sha{digest} as CurveHash;
            crate::api::curve_api!({limbs},CurveHash,rfc6979::bigint::U{nonce},{padded});""")
    exact(src["point"], """
        #[derive(Clone,Copy,Debug)]
        pub(crate) struct Point<const N:usize> {x:Uint<N>,y:Uint<N>,z:Uint<N>,}""", """
        impl<const N:usize> Zeroize for Point<N> {
            fn zeroize(&mut self) {
                self.x.0.zeroize(); self.y.0.zeroize(); self.z.0.zeroize();
            }
        }""", """
        fn mul_generator(&self,mut scalar:Uint<N>)->Point<N> {
            let rows=self.bits.div_ceil(3); let mut result=Point::identity();
            for row in (0..rows).rev() {
                let doubled=result.double(self);
                result.zeroize(); result=doubled;
                let digit=scalar.bit(row)|(scalar.bit(row+rows)<<1)|(scalar.bit(row+2*rows)<<2);
                let mut selected=self.table.select(digit);
                let sum=result.add(&selected,self);
                result.zeroize(); selected.zeroize(); result=sum;
            }
            scalar.zeroize(); result
        }""")
    exact(src["arithmetic"], """
        #[derive(Clone,Copy,Debug,Eq,PartialEq)]
        pub(crate) struct Uint<const N:usize>(pub(crate) [u64;N]);""", """
        impl<const N:usize> Zeroize for Uint<N> {
            fn zeroize(&mut self) {self.0.zeroize();}
        }""", """
            let mut powers=[self.to_mont(Uint::ONE);16]; powers[1]=a;
            for digit in 2..powers.len() {powers[digit]=self.mul(powers[digit-1],a);}
            let top_window=top_bit/4;
            let mut result=powers[usize::from(exponent.window(top_window*4,4))];
            for index in (0..top_window).rev() {
                for _ in 0..4 {result=self.square(result);}
                let digit=usize::from(exponent.window(index*4,4));
                if digit!=0 {result=self.mul(result,powers[digit]);}
            }
            for power in &mut powers {power.zeroize();}
            result
        }""")


def hashes(src):
    exact(src["sha2"], """
        use zeroize::{Zeroize,Zeroizing};
        #[derive(Clone)]
        struct State {words:[u64;8],buffer:[u8;128],used:usize,bytes:u128,}
        impl Drop for State {
            fn drop(&mut self) {
                self.words.zeroize(); self.buffer.zeroize(); self.used.zeroize(); self.bytes.zeroize();
            }
        }""", """
        fn finish(&mut self,out:&mut [u8]) {
            self.buffer[self.used]=0x80; self.buffer[self.used+1..].fill(0);
            if self.used>=112 {compress(&mut self.words,&self.buffer); self.buffer.fill(0);}
            self.buffer[112..].copy_from_slice(&self.bytes.wrapping_mul(8).to_be_bytes());
            compress(&mut self.words,&self.buffer);
            for (chunk,word) in out.as_chunks_mut::<8>().0.iter_mut().zip(self.words.iter()) {
                chunk.copy_from_slice(&word.to_be_bytes());
            }
        }""", """
        macro_rules! hash { ($name:ident,$size:ty,$iv:expr)=>{
            #[derive(Clone)] pub(crate) struct $name(State);
            impl Default for $name {fn default()->Self {Self(State::new($iv))}}
            impl core::fmt::Debug for $name {
                fn fmt(&self,f:&mut core::fmt::Formatter<'_>)->core::fmt::Result {
                    f.debug_struct(stringify!($name)).finish_non_exhaustive()
                }
            }
            impl HashMarker for $name {}
            impl OutputSizeUser for $name {type OutputSize=$size;}
            impl BlockSizeUser for $name {type BlockSize=U128;}
            impl Update for $name {fn update(&mut self,data:&[u8]) {self.0.update(data);}}
            impl FixedOutput for $name {
                fn finalize_into(mut self,out:&mut Output<Self>) {self.0.finish(out);}
            }
        }; }""", '#[cfg(feature="p384")] hash!(Sha384,U48,', '#[cfg(feature="p521")] hash!(Sha512,U64,')
    exact(src["shake"], """
        use zeroize::{Zeroize,ZeroizeOnDrop};
        pub type Shake128=Shake<168>; pub type Shake256=Shake<136>;
        pub type Shake128Reader=ShakeReader<168>; pub type Shake256Reader=ShakeReader<136>;
        #[derive(Clone)] pub struct Shake<const RATE:usize> {state:[u64;25],pos:usize,}
        """, """
        #[derive(Clone)] pub struct ShakeReader<const RATE:usize> {state:[u64;25],pos:usize,}
        """, """
        macro_rules! state_impls { ($name:ident)=>{
            impl<const RATE:usize> Drop for $name<RATE> {
                fn drop(&mut self) {self.state.zeroize(); self.pos.zeroize();}
            }
            impl<const RATE:usize> ZeroizeOnDrop for $name<RATE> {}
            impl<const RATE:usize> fmt::Debug for $name<RATE> {
                fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {
                    f.debug_struct(stringify!($name)).finish_non_exhaustive()
                }
            }
        }; }
        state_impls!(Shake);
        state_impls!(ShakeReader);""")


def v160(src):
    # Reuse the serial/parallel entry and cloned-address checks. Both
    # variants pass the same borrowed key, cache and per-call randomizer.
    parallel_signing(src)
    exact(src["v160/mod.rs"], """
        pub type Signature=alloy_primitives::FixedBytes<SIGNATURE_BYTES>;""")
    exact(src["hash.rs"], """
        #[cfg(feature="shared-shake")]
        use lean_shake::{ExtendableOutput,Shake256,Shake256Reader,Update,XofReader};
        #[cfg(not(feature="shared-shake"))]
        use sha3::{Shake256,Shake256Reader,digest::{ExtendableOutput,Update,XofReader},};""", """
        fn secrets(&self,seed:&B256)->SecretReader {
            let mut hasher=Shake256::default();
            hasher.update(&self.0[..PREFIX_BYTES]); hasher.update(seed.as_slice());
            SecretReader(hasher.finalize_xof())
        }""", """
        pub(crate) struct SecretReader(Shake256Reader);
        impl SecretReader {
            pub(crate) fn take<const N:usize>(&mut self)->[u8;N] {
                let mut bytes=[0;N]; self.0.read(&mut bytes); bytes
            }
        }""")
    exact(src["signing.rs"], """
        use zeroize::Zeroize;
        pub(super) const COUNTER_LIMIT:u64=1<<32;
        #[derive(Clone,Copy,Debug,Eq,PartialEq)]
        pub enum SignError { RandomizerExhausted, CounterExhausted {layer:u8,}, }""", """
        pub struct SigningKey<'a> {
            pub(super) seed:&'a B256, pub(super) public_key:PublicKey, pub(super) top:TopTree,
        }
        impl fmt::Debug for SigningKey<'_> {
            fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {f.write_str("SigningKey { .. }")}
        }
        impl<'a> SigningKey<'a> {
            pub fn from_seed(seed:&'a B256)->Self {
                let (pk_seed,mut sk_prf)=expand_key(seed);
                sk_prf.0.zeroize();
                let mut public_key=PublicKey::ZERO;
                let top=build_top(seed,&pk_seed,&mut public_key);
                Self {seed,public_key,top,}
            }
            pub const fn public_key(&self)->PublicKey {self.public_key}""", """
        pub fn key_gen(secret_seed:&B256)->PublicKey {
            let (pk_seed,mut sk_prf)=expand_key(secret_seed);
            sk_prf.0.zeroize();
            let mut public_key=PublicKey::ZERO;""", """
        pub fn sign(secret_seed:&B256,message:&Message)->Result<Signature,SignError> {
            sign_with_limit(secret_seed,message,COUNTER_LIMIT)
        }
        fn build_top(seed:&B256,pk_seed:&Node,public_key:&mut PublicKey)->TopTree {
            public_key[..NODE_BYTES].copy_from_slice(pk_seed.as_slice());
            let mut address=HashContext::new(public_key);
            let top=TopTree::new(&mut address,seed);
            public_key[NODE_BYTES..].copy_from_slice(top.root().as_slice());
            top
        }""", """
        fn expand_key(seed:&B256)->(Node,B256) {
            let mut prefix=PublicKey::ZERO;
            prefix[..SEED_TAG.len()].copy_from_slice(SEED_TAG);
            prefix[NODE_BYTES-1]=KEPT_HEIGHT as u8;
            let mut address=HashContext::new(&prefix);
            address.set_domain(9,0);
            let mut secrets=address.secrets(seed);
            (Node::new(secrets.take()),B256::new(secrets.take()))
        }""", """
        fn randomizer(sk_prf:&B256,pk_seed:&Node,message:&Message)->Node {
            let mut input=[0;32+NODE_BYTES+2+CONTEXT.len()+super::MESSAGE_BYTES];
            input[..32].copy_from_slice(sk_prf.as_slice());
            input[32..32+NODE_BYTES].copy_from_slice(pk_seed.as_slice());
            let frame_start=32+NODE_BYTES;
            input[frame_start+1]=CONTEXT.len() as u8;
            input[frame_start+2..frame_start+2+CONTEXT.len()].copy_from_slice(CONTEXT);
            input[frame_start+2+CONTEXT.len()..].copy_from_slice(message.as_slice());
            let digest=keccak256_uncached(input.as_slice());
            input.zeroize();
            truncate(digest)
        }""", """
        fn sign_with_limit(seed:&B256,message:&Message,counter_limit:u64,)->Result<Signature,SignError> {
            let (pk_seed,mut sk_prf)=expand_key(seed);
            let mut public_key=PublicKey::ZERO;
            let top=build_top(seed,&pk_seed,&mut public_key);
            let initial=randomizer(&sk_prf,&pk_seed,message);
            sk_prf.0.zeroize();
            sign_prepared(seed,message,counter_limit,&public_key,&top,initial,
                #[cfg(feature="v160-parallel")] None,)
        }
        pub(super) fn sign_prepared(seed:&B256,message:&Message,counter_limit:u64,
            public_key:&PublicKey,top:&TopTree,initial:Node,
            #[cfg(feature="v160-parallel")] pool:Option<&rayon_core::ThreadPool>,)->Result<Signature,SignError> {
            let mut address=HashContext::new(public_key);
            let (rho,digest,mut index)=find_randomizer(public_key,message,initial,counter_limit)
                .ok_or(SignError::RandomizerExhausted)?;
            let mut tree_index=index;
            let bottom_leaf=super::params::take_layer(&mut tree_index,LAYER_HEIGHTS[0]);
            let mut serialized=Signature::ZERO;
            serialized[..NODE_BYTES].copy_from_slice(rho.as_slice());
            address.set_tree(0,tree_index);
            let mut node=fors::sign(&mut address,seed,&digest,bottom_leaf,
                &mut serialized[NODE_BYTES..NODE_BYTES+FORS_BYTES],);
            let mut offset=NODE_BYTES+FORS_BYTES; let mut layer=0;
            while layer<LAYER_HEIGHTS.len() {
                let height=LAYER_HEIGHTS[layer];
                let leaf=super::params::take_layer(&mut index,height);
                address.set_tree(layer as u32,index);
                let layer_bytes=WOTS_BYTES+height as usize*NODE_BYTES;
                let output=&mut serialized[offset..offset+layer_bytes];
                if wots::sign(&mut address,seed,leaf,&node,&mut output[..WOTS_BYTES],counter_limit,).is_none() {
                    serialized.0.zeroize();
                    return Err(SignError::CounterExhausted {layer:layer as u8});
                }
                let mut path=[Node::ZERO;MAX_TREE_HEIGHT];
                if layer==LAYER_HEIGHTS.len()-1 {path=top.path(leaf);}
                else {
                    node=build_xmss(&mut address,seed,height,leaf,&mut path[..height as usize],
                        #[cfg(feature="v160-parallel")] pool,);
                }
                super::signature::write_nodes(&mut output[WOTS_BYTES..],&path);
                offset+=layer_bytes; layer+=1;
            }
            Ok(serialized)
        }""")
    exact(src["tree.rs"], """
        pub(crate) enum TreeKind {
            Xmss, Fors {tree_index:u32,key_pair:u32,secrets:SecretReader,},
        }
        """, """
        fn build_tree(address:&mut HashContext,seed:&B256,mut kind:TreeKind,height:u32,
                      target:u32,path:&mut [Node],)->(Node,Node) {
            build_subtree(address,seed,&mut kind,(height,0),target,path)
        }""", """
        fn top_root(address:&mut HashContext,seed:&B256,mut root:Node,)
                ->(Node,[Node;MAX_TREE_HEIGHT-KEPT_HEIGHT]) {
            address.set_domain(8,0); let mut reader=address.secrets(seed);
            let mut surrogates=[Node::ZERO;MAX_TREE_HEIGHT-KEPT_HEIGHT];
            address.set_domain(HYPERTREE,0); let mut i=0;
            while i<surrogates.len() {
                surrogates[i]=Node::new(reader.take());
                address.set_position((KEPT_HEIGHT+i+1) as u32,0);
                root=address.hash_parent(&root,&surrogates[i].0,false);
                i+=1;
            }
            (root,surrogates)
        }
        pub(crate) struct TopTree {
            nodes:[Node;2*TOP_LEAVES],surrogates:[Node;MAX_TREE_HEIGHT-KEPT_HEIGHT],
        }
        impl TopTree {
            pub(crate) fn new(address:&mut HashContext,seed:&B256)->Self {
                address.set_tree((LAYER_HEIGHTS.len()-1) as u32,0);
                let mut nodes=[Node::ZERO;2*TOP_LEAVES]; let mut index=0;
                while index<TOP_LEAVES {
                    nodes[TOP_LEAVES+index]=wots::public_leaf(address,seed,index as u32);
                    index+=1;
                }
                let mut width=TOP_LEAVES/2; let mut height=0;
                while height<KEPT_HEIGHT {
                    height+=1; let mut index=0;
                    while index<width {
                        let at=width+index;
                        address.set_domain(HYPERTREE,0); address.set_position(height as u32,index as u32);
                        nodes[at]=address.hash_parent(&nodes[2*at],&nodes[2*at+1].0,false);
                        index+=1;
                    }
                    width>>=1;
                }
                let (root,surrogates)=top_root(address,seed,nodes[1]);
                nodes[1]=root;
                Self {nodes,surrogates}
            }
            pub(crate) const fn root(&self)->Node {self.nodes[1]}
            pub(crate) fn path(&self,leaf:u32)->[Node;MAX_TREE_HEIGHT] {
                core::array::from_fn(|level| {
                    if level<KEPT_HEIGHT {self.nodes[((TOP_LEAVES+leaf as usize)>>level)^1]}
                    else {self.surrogates[level-KEPT_HEIGHT]}
                })
            }
        }""")
    exact(src["fors.rs"], """
                let secrets=address.secrets(seed);
                let (root,secret)=super::tree::build_tree(address,seed,
                    super::tree::TreeKind::Fors {tree_index:tree_index as u32,key_pair,secrets,},
                    FORS_HEIGHT,selected,&mut path,);
                let opening=&mut output[tree_index*FORS_OPENING_BYTES..(tree_index+1)*FORS_OPENING_BYTES];
                opening[..NODE_BYTES].copy_from_slice(secret.as_slice());
        """)
    exact(src["wots/core.rs"], """
        fn chain_secrets(address:&mut HashContext,seed:&B256,key_pair:u32)->SecretReader {
            address.set_domain(WOTS_PRF,key_pair); address.set_position(0,0);
            let secrets=address.secrets(seed); address.set_domain(WOTS_CHAIN,key_pair); secrets
        }""")


def check(root: Path) -> list[str]:
    crates = root / "crates"
    curve = {name: (crates / f"ecdsa/src/{name}.rs").read_text(encoding="utf-8")
             for name in ("api", "point", "arithmetic", "p384", "p521", "sha2")}
    curve["shake"] = (crates / "shake/src/lib.rs").read_text(encoding="utf-8")
    sphincs = {name: (crates / "sphincs/src" / name).read_text(encoding="utf-8")
               for name in ("signing.rs", "tree.rs", "hash.rs", "fors.rs", "v160/mod.rs", "wots/core.rs")}
    ecdsa(curve)
    hashes(curve)
    v160(sphincs)

    return reject_changes((
        ("ecdsa-point", ecdsa, curve, "point", "self.y.0.zeroize();", ""),
        ("ecdsa-scalar", ecdsa, curve, "point", "scalar.zeroize();", "return result; scalar.zeroize();"),
        ("ecdsa-redaction", ecdsa, curve, "api", '&"[REDACTED]"', "&self.scalar.0"),
        ("sha2-counter", hashes, curve, "sha2", "self.bytes.zeroize();", ""),
        ("shake-reader", hashes, curve, "shake", "state_impls!(ShakeReader);", ""),
        ("v160-borrow", v160, sphincs, "signing.rs", "pub(super) seed: &'a B256,", "pub(super) seed: B256,"),
        ("v160-surrogate", v160, sphincs, "tree.rs", "surrogates[i] = Node::new(reader.take());",
         "surrogates[i] = Node::from_slice(&seed[..20]);"),
        ("v160-cache", v160, sphincs, "tree.rs", "nodes[1] = root;", "nodes[1] = Node::from_slice(&seed[..20]);"),
        ("v160-discard", v160, sphincs, "signing.rs", "serialized.0.zeroize();", ""),
        ("v160-layer", v160, sphincs, "signing.rs", "layer: layer as u8", "layer: 0"),
        ("v160-input", v160, sphincs, "signing.rs", "input.zeroize();", ""),
        ("v160-prf", v160, sphincs, "v160/mod.rs", "sk_prf.0.zeroize();", ""),
    ))
