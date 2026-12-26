"""Rust scopes used by the ML-DSA and SLH-DSA cleanup traces.

Match contiguous declarations and the stores, handoffs and exits that are
not implicit in the MIR ownership trace. Reuse the existing SLH recognizers.
"""

from pathlib import Path

from dsa_slh_wrapper import algorithm, tokens, wrapper


def exact(source, *blocks):
    if "/*" in source:
        raise ValueError("Cleanup matcher requires Rust line comments")
    text = f" {tokens(source)} "
    for block in blocks:
        if text.count(f" {tokens(block)} ") != 1:
            raise ValueError("Unexpected cleanup scope: " + " ".join(block.split())[:96])


def ml(src):
    exact(src["mod"], "use zeroize::Zeroizing;", """
        native_params!(MlDsa44,U1312,U2420,4,4,1312,95_232,algorithm::ML44);
        native_params!(MlDsa65,U1952,U3309,6,5,1952,261_888,algorithm::ML65);
        pub struct SigningKey<P:MlDsaParams> { secret:P::Secret,public:VerifyingKey<P>, }
        impl<P:MlDsaParams> fmt::Debug for SigningKey<P> {
            fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {
                f.debug_struct("SigningKey").finish_non_exhaustive()
            }
        }
        impl<P:MlDsaParams> SigningKey<P> {
            pub fn from_seed(seed:&[u8;32])->Self { P::expand(seed) }
            pub const fn verifying_key_ref(&self)->&VerifyingKey<P> { &self.public }
            pub fn verifying_key(&self)->VerifyingKey<P> {
                VerifyingKey { key:self.public.key.clone(),encoded:self.public.encoded.clone(), }
            }
        """, """
            pub fn sign_randomized_into<R:rand_core::TryCryptoRng+?Sized>(&self,message:&[u8],
                context:&[u8],rng:&mut R,output:&mut [u8],)->Result<(),Error> {
                if context.len()>255 || output.len()!=P::SignatureSize::USIZE { return Err(Error::new()); }
                let mut random=Zeroizing::new([0;32]);
                rng.try_fill_bytes(&mut random[..]).map_err(|_| Error::new())?;
                self.sign_into_inner(message,context,&random,output)
            }
            fn sign_into_inner(&self,message:&[u8],context:&[u8],random:&[u8;32],
                               output:&mut [u8],)->Result<(),Error> {
                P::sign(&self.secret,&self.public.key,message,context,random,output,)
            }
        }
        pub struct VerifyingKey<P:MlDsaParams> { encoded:EncodedKey<P>,key:P::Public, }
        impl<P:MlDsaParams> fmt::Debug for VerifyingKey<P> {
            fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {
                f.debug_struct("VerifyingKey").field("encoded",&self.encoded).finish_non_exhaustive()
            }
        }""")
    exact(src["polynomial"], "use zeroize::{Zeroize,Zeroizing};", "const N:usize=256;", """
        pub(crate) struct Poly(pub(crate) [i32;N]);
        impl Zeroize for Poly { fn zeroize(&mut self) { self.0.zeroize(); } }""", """
        let mut block=Zeroizing::new([0;136]);""",
        "let mut packed=Zeroizing::new([0;640]);",
        "let mut pending=Zeroizing::new(0u32);", """
        fn seeded_xof(seed:&[u8;64],nonce:u16)->impl XofReader {
            let mut xof=Shake256::default();
            xof.update(seed); xof.update(&nonce.to_le_bytes()); xof.finalize_xof()
        }""")
    exact(src["algorithm"], "use zeroize::{Zeroize,Zeroizing};", """
        pub struct Public<const K:usize,const L:usize> {
            matrix:Matrix<K,L>,t1_ntt:[Poly;K],tr:[u8;64],
        }
        struct SecretMaterial<const K:usize,const L:usize> {
            k:[u8;32],s1_ntt:[Poly;L],s2_ntt:[Poly;K],t0_ntt:[Poly;K],
        }
        impl<const K:usize,const L:usize> Zeroize for SecretMaterial<K,L> {
            fn zeroize(&mut self) {
                self.k.zeroize(); self.s1_ntt.zeroize(); self.s2_ntt.zeroize(); self.t0_ntt.zeroize();
            }
        }""", """
        pub struct Secret<const K:usize,const L:usize,const PK:usize> {
            secret:Zeroizing<SecretMaterial<K,L>>,
        }
        fn xof(output:&mut [u8],inputs:&[&[u8]]) {
            let mut state=Shake256::default();
            for part in inputs {state.update(part);}
            state.finalize_xof().read(output);
        }""", """
        fn from_seed<P>(seed:&[u8;32],eta:i32)->SigningKey<P>
        where P:MlDsaParams<Secret=Self,Public=Public<K,L>>, EncodedKey<P>:From<[u8;PK]>, {
            let mut expanded=Zeroizing::new([0u8;128]);
            xof(&mut expanded[..],&[seed,&[K as u8,L as u8]]);
            let (rho,rest)=expanded.split_at(32);
            let (rho_prime,k)=rest.split_at(64);
            let rho_prime=rho_prime.try_into().expect("64-byte sampling seed");
            let mut secret=Zeroizing::new(SecretMaterial {
                k:k.try_into().expect("32-byte signing seed"),
                s1_ntt:array::from_fn(|i| Poly::sample_eta(rho_prime,i as u16,eta)),
                s2_ntt:array::from_fn(|i| Poly::sample_eta(rho_prime,(L+i) as u16,eta)),
                t0_ntt:[const {Poly::ZERO};K],
            });
            for poly in &mut secret.s1_ntt {poly.ntt();}
            let mut public=VerifyingKey::<P> {
                key:Public {
                    matrix:matrix(rho.try_into().expect("32-byte matrix seed")),
                    t1_ntt:[const {Poly::ZERO};K], tr:[0;64],
                }, encoded:[0;PK].into(),
            };
            let Public {matrix,t1_ntt,tr}=&mut public.key;
            public.encoded[..32].copy_from_slice(rho);
            for (i,(row,bytes)) in matrix.iter().zip(public.encoded[32..].chunks_exact_mut(T1_BYTES)).enumerate() {
                let mut t=Zeroizing::new(row_product(row,&secret.s1_ntt));
                t.intt(); t.add(&secret.s2_ntt[i]);
                pack(bytes,10,|j| {
                    let high=(t.0[j]+(1<<(D-1))-1)>>D;
                    let scaled=high<<D;
                    t1_ntt[i].0[j]=scaled;
                    secret.t0_ntt[i].0[j]=canonical(t.0[j]-scaled);
                    high as u32
                });
                t1_ntt[i].ntt(); secret.t0_ntt[i].ntt(); secret.s2_ntt[i].ntt();
            }
            xof(tr,&[&public.encoded]);
            SigningKey {secret:Self {secret},public,}
        }""", """
        fn sign<const GAMMA2:i32>(&self,params:Params,public:&Public<K,L>,message:&[u8],
            context:&[u8],random:&[u8;32],signature:&mut [u8],)->Result<(),Error> {
            let len=u8::try_from(context.len()).map_err(|_| Error::new())?;
            let mu=message_hash(&public.tr,message,context,len);
            let mut mask_seed=Zeroizing::new([0;64]);
            xof(&mut mask_seed[..],&[&self.secret.k,random,&mu]);
            let (challenge_bytes,rest)=signature.split_at_mut(params.challenge_len);
            let z_bits=params.gamma1.ilog2() as usize+1; let z_width=N*z_bits/8;
            let (z_bytes,packed_hint)=rest.split_at_mut(L*z_width);
            let (hint_positions,hint_counts)=packed_hint.split_at_mut(params.omega);
            let w1_bits=w1_bits::<GAMMA2>();
            for nonce in (0..=usize::from(u16::MAX)+1-L).step_by(L) {
                let mut z:Zeroizing<[Poly;L]>=Zeroizing::new(array::from_fn(|i| {
                    Poly::sample_mask(&mask_seed,(nonce+i) as u16,params.gamma1)
                }));
                let mut w:Zeroizing<[Poly;K]>={""", """
                if invalid!=0 {continue;}
                let mut hints=Zeroizing::new([[0u8;N];K]);
        """, """
                if invalid!=0 || weight>params.omega {continue;}
                for (poly,bytes) in z.iter().zip(z_bytes.chunks_exact_mut(z_width)) {
                    pack(bytes,z_bits,|i| {(params.gamma1-center(poly.0[i])) as u32});
                }
                challenge_bytes.copy_from_slice(trial_challenge);
                let mut written=0;
                for (row,count) in hints.iter().zip(hint_counts.iter_mut()) {
                    for (index,bit) in row.iter().enumerate() {
                        if *bit!=0 {hint_positions[written]=index as u8; written+=1;}
                    }
                    *count=written as u8;
                }
                hint_positions[written..].fill(0);
                return Ok(());
            }
            Err(Error::new())
        }""")


def slh(src):
    # Checked import, Debug and RNG failures, signature output, scalar FORS
    # selection and cleanup, and top-tree writes (including root mismatch).
    wrapper(src["lib"])
    algorithm(src)
    exact(src["lib"], "use zeroize::{Zeroize,ZeroizeOnDrop,Zeroizing};", """
        pub struct SigningKey<P:SlhDsaParams>(Array<u8,P::SkLen>);
        impl<P:SlhDsaParams> fmt::Debug for SigningKey<P> {
            fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {
                f.debug_struct("SigningKey").finish_non_exhaustive()
            }
        }
        impl<P:SlhDsaParams> Drop for SigningKey<P> {
            fn drop(&mut self) {self.0.as_mut_slice().zeroize();}
        }
        impl<P:SlhDsaParams> ZeroizeOnDrop for SigningKey<P> {}""", """
        impl<P:SlhDsaParams> TryFrom<&[u8]> for SigningKey<P> {
            type Error=Error;
            fn try_from(bytes:&[u8])->Result<Self,Error> {
                Array::try_from(bytes).map(Self).map_err(|_| Error::new())
            }
        }
        pub struct PreparedSigningKey<'a,P:SlhDsaParams> {
            key:&'a SigningKey<P>, nodes:&'a [u8],
        }
        impl<P:SlhDsaParams> fmt::Debug for PreparedSigningKey<'_,P> {
            fn fmt(&self,f:&mut fmt::Formatter<'_>)->fmt::Result {
                f.debug_struct("PreparedSigningKey").finish_non_exhaustive()
            }
        }""")
    exact(src["params"], """
            fn prepare_top_tree(sk:&[u8],nodes:&mut [u8])->bool {
                algorithm::$params.prepare_top_tree(sk,nodes)
            }
            fn sign(sk:&[u8],message:&[u8],context:&[u8],randomness:Option<&[u8]>,
                    output:&mut [u8],top_nodes:Option<&[u8]>,)->bool {
                algorithm::$params.sign(sk,message,context,randomness,output,top_nodes)
            }
        """, """
        parameter_set!(Shake128s,U16,U64,U32,U7856,SHAKE128S);
        parameter_set!(Shake256s,U32,U128,U64,U29792,SHAKE256S);
        parameter_set!(Shake256f,U32,U128,U64,U49856,SHAKE256F);""")
    exact(src["fors"], "use zeroize::Zeroizing;", """
            fn group(&self,first:usize,leaves:&mut [[u8;N]],target:usize,selected:&mut [u8]) {
                if let Ok(full)=<&mut [[u8;N];WIDTH]>::try_from(&mut *leaves) {
                    let mut values=Zeroizing::new([[0;N];WIDTH]);
                    for value in values.iter_mut() {value.copy_from_slice(self.seed);}
                    self.hashes.short_nodes(array::from_fn(|lane| self.prf.position(0,first+lane)),&mut values,);
                    if let Some(value)=target.checked_sub(first).and_then(|lane| values.get(lane)) {
                        selected.copy_from_slice(value);
                    }
                    self.hashes.short_nodes(array::from_fn(|lane| self.tree.position(0,first+lane)),&mut values,);
                    full.copy_from_slice(values.as_slice());
                } else {
                    for (lane,leaf) in leaves.iter_mut().enumerate() {
                        let i=first+lane;
                        let value=Zeroizing::new(self.hashes.node(self.prf.position(0,i),self.seed));
                        if i==target {selected.copy_from_slice(value.as_slice());}
                        *leaf=self.hashes.node(self.tree.position(0,i),value.as_slice());
                    }
                }
            }
        """)
    exact(src["wots"], """
                for start in (0..tail).step_by(WIDTH) {
                    let mut values=Zeroizing::new([[0u8;N];WIDTH]);
                    for value in values.iter_mut() {value.copy_from_slice(sk_seed);}
                    self.short_nodes(array::from_fn(|i| prf.position(start+i,0)),&mut values);
                    for step in 0..=15 {
                        if let Some((lengths,signature))=&mut sign {
                            for (i,value) in values.iter().enumerate() {
                                let chain=start+i;
                                if step==usize::from(lengths[chain]) {
                                    signature[chain*N..][..N].copy_from_slice(value);
                                }
                            }
                        }
                        if step<15 {
                            self.short_nodes(array::from_fn(|i| hash.position(start+i,step)),&mut values,);
                        }
                    }
                    for value in values.iter() {ends.update(value);}
                }
                tail
            };
            for i in tail..chains {
                let mut value=self.node(prf.position(i,0),sk_seed);
                let mut start=0;
                if let Some((digits,sig))=&mut sign {
                    start=digits[i];
                    self.walk(hash,i,0..start,&mut value); sig[i*N..][..N].copy_from_slice(&value);
                }
                self.walk(hash,i,start..15,&mut value); ends.update(&value);
            }
        """)
    exact(src["hash"], """
        fn finish<const N:usize>(hash:Shake256)->[u8;N] {
            let mut out=[0;N]; hash.finalize_xof_into(&mut out); out
        }
        pub(super) struct Hashes<const N:usize>(
            Shake256, #[cfg(all(target_arch="x86_64",target_feature="sse2"))] [u8;N],
        );
        impl<const N:usize> Hashes<N> {
            pub(super) fn new(pk_seed:&[u8])->Self {
                Self(Shake256::default().chain(pk_seed),
                    #[cfg(all(target_arch="x86_64",target_feature="sse2"))]
                    pk_seed.try_into().expect("public seed width"),)
            }
            pub(super) fn start(&self,addr:Address)->Shake256 {self.0.clone().chain(addr.0)}
            pub(super) fn node(&self,addr:Address,value:&[u8])->[u8;N] {
                finish(self.start(addr).chain(value))
            }""", """
        fn short_nodes(&self,addresses:[Address;WIDTH],values:&mut [[u8;N];WIDTH]) {
            self.short_hashes(addresses,values,None);
        }""", """
        fn short_hashes(&self,addresses:[Address;WIDTH],values:&mut [[u8;N];WIDTH],
                        right:Option<&[[u8;N];WIDTH]>,) {
            use core::array; use zeroize::Zeroize;
            const {assert!(N==16 || N==32)};
            let mut state=[Word::new([0;WIDTH]);25]; let words=N/8;
            for (slot,bytes) in state.iter_mut().zip(self.1.as_chunks::<8>().0) {
                *slot=Word::new([u64::from_le_bytes(*bytes);WIDTH]);
            }
            for i in 0..4 {
                state[words+i]=Word::new(array::from_fn(|lane| {
                    u64::from_le_bytes(addresses[lane].0.as_chunks::<8>().0[i])
                }));
            }
            let pack=|input:&[[u8;N];WIDTH],i:usize| {
                Word::new(array::from_fn(|lane| {u64::from_le_bytes(input[lane].as_chunks::<8>().0[i])}))
            };
            for i in 0..words {state[words+4+i]=pack(values,i);}
            let mut suffix=2*words+4;
            if let Some(right)=right {
                for i in 0..words {state[suffix+i]=pack(right,i);}
                suffix+=words;
            }
            if suffix==16 {state[16]=Word::new([(1<<63)|0x1f;WIDTH]);}
            else {state[suffix]=Word::new([0x1f;WIDTH]); state[16]=Word::new([1<<63;WIDTH]);}
            permute(&mut state);
            for (word,packed) in state[..words].iter().enumerate() {
                let mut lanes=packed.to_array();
                for (dst,output) in values.iter_mut().zip(lanes.iter()) {
                    dst.as_chunks_mut::<8>().0[word]=output.to_le_bytes();
                }
                lanes.zeroize();
            }
            bytemuck::cast_slice_mut::<Word,u64>(&mut state).zeroize();
        }""")


def check(root: Path) -> list[str]:
    crates = root / "crates"
    native = crates / "ml-dsa/src/native"
    slh_src = crates / "slh-dsa/src"
    m = {name: (native / (name + ".rs")).read_text(encoding="utf-8")
         for name in ("mod", "algorithm", "polynomial")}
    s = {Path(name).name: (slh_src / (name + ".rs")).read_text(encoding="utf-8")
         for name in ("lib", "params", "algorithm", "algorithm/tree", "algorithm/wots",
                      "algorithm/fors", "algorithm/hash")}
    ml(m)
    slh(s)

    return reject_changes((
        ("ml-secret-field", ml, m, "algorithm", "self.s2_ntt.zeroize();", ""),
        ("ml-mask", ml, m, "polynomial", "Zeroizing::new(0u32)", "core::mem::ManuallyDrop::new(0u32)"),
        ("ml-retry", ml, m, "algorithm", "if invalid != 0 {", "if invalid != 0 { core::mem::forget(z);"),
        ("ml-debug", ml, m, "mod", 'debug_struct("SigningKey")',
         'debug_struct("SigningKey").field("key",&self.public.encoded)'),
        ("slh-import", slh, s, "lib", "self.0.as_mut_slice().zeroize();", ""),
        ("slh-fors", slh, s, "algorithm", "value.zeroize();",
         "if i == target { return leaf; } value.zeroize();"),
        ("slh-wots", slh, s, "wots", "Zeroizing::new([[0u8; N]; WIDTH])", "[[0u8; N]; WIDTH]"),
        ("slh-lanes", slh, s, "hash", "lanes.zeroize();", ""),
        ("slh-early-state", slh, s, "hash", "permute(&mut state);",
         "if right.is_some() { return; } permute(&mut state);"),
        ("slh-state", slh, s, "hash", "bytemuck::cast_slice_mut::<Word, u64>(&mut state).zeroize();", ""),
        ("slh-cache", slh, s, "algorithm", "leaf.copy_from_slice(&hashes.wots_leaf(addr, i, sk_seed, None));",
         "leaf.copy_from_slice(sk_seed);"),
    ))


def reject_changes(cases):
    """Exercise recognizers on changed source, independently of the input hashes."""
    rejected = []
    for name, check_flow, src, file, before, after in cases:
        if src[file].count(before) != 1:
            raise ValueError(f"Stale cleanup control: {name}")
        try:
            check_flow({**src, file: src[file].replace(before, after)})
        except ValueError:
            rejected.append(name)
        else:
            raise ValueError(f"Accepted cleanup mutation: {name}")
    return rejected
