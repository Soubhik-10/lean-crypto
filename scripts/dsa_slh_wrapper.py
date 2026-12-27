"""Closed SLH-DSA wrapper translation and checks of native data flow.

Accept only the reviewed, pinned Rust syntax. Match whole wrapper bodies,
including argument order, short-circuit guards and Result propagation.
The native checks below cover selected operations, not arbitrary Rust.
"""

import re

from dsa_native_mir import SLH, blocks, body


def tokens(text):
    return " ".join(re.findall(r'"[^"\n]*"|\w+|\S', re.sub(r"//[^\n]*", "", text)))


def require(source, *operations):
    """Match adjacent Rust tokens, in execution/source order, inside one body."""
    rest = tokens(source)
    for operation in operations:
        _, match, rest = rest.partition(tokens(operation))
        if not match:
            raise ValueError(f"Missing SLH operation: {operation}")


def functions(source):
    # Only the simple method headers in lib.rs and algorithm.rs are accepted.
    return re.findall(r"^    (?:pub(?:\(\w+\))? )?(?:const )?fn (\w+)(?:<[^\n]*?>)?"
                      r"\(([^(){};]*)\)\s*(?:-> [^\n{]+)?\{\n(.*?)^    \}", source, re.M | re.S)


def wrapper(source):
    require(source, "pub const TOP_TREE_CACHE_LEN:usize=P::TOP_TREE_CACHE_LEN;")
    methods = functions(source)
    if len(methods) != 25:
        raise ValueError(f"Expected 25 SLH wrapper methods, found {len(methods)}")

    def expect(name, args, body):
        actual, params, code = methods.pop(0)
        names = re.findall(r"(?:^|,)\s*(?:&(?:'a |mut )?)?(\w+)\s*(?::|(?=,|$))", params)
        if (actual, names, tokens(code)) != (name, args.split(), tokens(body)):
            raise ValueError(f"Unexpected SLH method {name}: {actual}({params}) {code}")

    def debug(name):
        expect("fmt", "self f", f'f.debug_struct("{name}").finish_non_exhaustive()')

    def parse():
        expect("try_from", "bytes", "Array::try_from(bytes).map(Self).map_err(|_| Error::new())")

    def signing(prepared):
        key = "self.key" if prepared else "self"
        top = "Some(self.nodes)" if prepared else "None"
        expect("sign_with_context", "self message context", f"{key}.sign(message,context,{top})")
        expect("sign_randomized", "self message context rng",
               f"{key}.sign_randomized_inner(message,context,rng,{top})")
        if not prepared:
            expect("sign_randomized_inner", "self message context rng top_nodes", """
                let mut bytes = Array::<u8,P::SigLen>::default();
                self.randomized_into(message,context,rng,top_nodes,bytes.as_mut_slice())?;
                Ok(Signature(bytes))""")
            expect("sign", "self message context top_nodes", """
                let mut bytes = Array::<u8,P::SigLen>::default();
                self.sign_into(message,context,None,top_nodes,bytes.as_mut_slice())?;
                Ok(Signature(bytes))""")
        expect("sign_with_context_into", "self message context output",
               f"{key}.sign_into(message,context,None,{top},output)")
        expect("sign_randomized_into", "self message context rng output",
               f"{key}.randomized_into(message,context,rng,{top},output)")

    debug("SigningKey")
    expect("drop", "self", "self.0.as_mut_slice().zeroize();")
    expect("new", "rng", """
        let n = P::N::USIZE;
        let mut key = Self(Array::default());
        let (seed,rest) = key.0.split_at_mut(n);
        let (prf,rest) = rest.split_at_mut(n);
        let (pk_seed,root) = rest.split_at_mut(n);
        rng.fill_bytes(seed); rng.fill_bytes(prf); rng.fill_bytes(pk_seed);
        P::public_root(seed,pk_seed,root);
        key""")
    expect("from_bytes_checked", "bytes", """
        let key = Self::try_from(bytes)?;
        let n = P::N::USIZE;
        let (pk_seed,root) = key.0[2*n..].split_at(n);
        let mut computed = Array::<u8,P::N>::default();
        P::public_root(&key.0[..n],pk_seed,&mut computed);
        if computed.as_slice()!=root { return Err(Error::new()); }
        Ok(key)""")
    expect("to_bytes", "self", "self.0.clone()")
    expect("verifying_key", "self", """
        let mut key = Array::default();
        key.copy_from_slice(&self.0[2 * P::N::USIZE..]); VerifyingKey(key)""")
    expect("prepare", "self nodes", """
        if nodes.len()!=Self::TOP_TREE_CACHE_LEN || !P::prepare_top_tree(&self.0,nodes) {
            return Err(Error::new());
        }
        Ok(PreparedSigningKey { key:self,nodes })""")
    signing(False)
    expect("randomized_into", "self message context rng top_nodes output", """
        if context.len()>255 || output.len()!=P::SigLen::USIZE { return Err(Error::new()); }
        let mut random = Zeroizing::new(Array::<u8,P::N>::default());
        rng.try_fill_bytes(random.as_mut_slice()).map_err(|_| Error::new())?;
        self.sign_into(message,context,Some(random.as_slice()),top_nodes,output)""")
    expect("sign_into", "self message context randomness top_nodes output", """
        if P::sign(&self.0,message,context,randomness,output,top_nodes) {
            Ok(())
        } else { Err(Error::new()) }""")
    parse()
    debug("PreparedSigningKey")
    signing(True)
    parse()
    expect("as_ref", "self", "&self.0")
    expect("verify_with_context", "self message context signature",
           "P::verify(&self.0,message,context,signature)")
    expect("as_ref", "self", "&self.0")
    if methods:
        raise ValueError("Untranslated SLH methods")


def dispatch(source, mir):
    require(source, """($name:ident,$n:ty,$sk:ty,$pk:ty,$sig:ty,$params:ident)""",
            """impl SlhDsaParams for $name {
                type N=$n; type SkLen=$sk; type VkLen=$pk; type SigLen=$sig;
            }""",
            "const TOP_TREE_CACHE_LEN:usize=algorithm::$params.top_tree_cache_len();")
    rows = re.findall(r"^parameter_set!\((\w+), U(\d+), U(\d+), U(\d+), U(\d+), (\w+)\);$",
                      source, re.M)
    if len(rows) != len(SLH) or {"SlhDsa" + a: b for a, *_, b in rows} != SLH:
        raise ValueError("SLH parameter dispatch disagrees with native MIR")
    # Connect each expanded call to its promoted constant. A width comparison
    # alone cannot distinguish Shake256s from Shake256f.
    methods = {"public_root": 2, "prepare_top_tree": 2, "sign": 6, "verify": 4}
    signatures = re.findall(
        r"^fn params::<impl at [^>]+>::(public_root|prepare_top_tree|sign|verify)\([^\n]+\n"
        r"(.*?)^}\n\nconst params::<impl at [^>]+>::\1::promoted\[0\]: &Params<(\d+)> = \{\n"
        r"(.*?)^}", mir, re.M | re.S)
    expected = {(m, name): (n, table) for name, n, *_, table in rows for m in methods}
    for method, code, width, promoted in signatures:
        call = " ".join(re.sub(r"Storage(?:Live|Dead)\(_\d+\);", "", blocks(code)).split())
        variant = re.search(r"const <params::(\w+) as sealed::Algorithm>", call)
        if not variant or (method, variant[1]) not in expected:
            raise ValueError(f"Unexpected SLH dispatch: {call}")
        n, table = expected.pop((method, variant[1]))
        if n != width or " ".join(blocks(promoted).split()) != (
                f"bb0: {{ _1 = const algorithm::{table}; _0 = &_1; return; }}"):
            raise ValueError(f"Wrong SLH table for {variant[1]}::{method}")
        args = "".join(f", move _{i+1}" for i in range(methods[method]))
        result = "_7" if method == "public_root" else "_0"
        copy = ("_6 = &_7; _5 = copy _6 as &[u8] (PointerCoercion(Unsize, Implicit)); "
                "_4 = slice::copy_from_slice_impl::<u8>(move _3, move _5) -> "
                "[return: bb2, unwind continue]; } bb2: { ") if method == "public_root" else ""
        if call != (f"bb0: {{ {result} = Params::<{n}>::{method}(const <params::{variant[1]} "
                    f"as sealed::Algorithm>::{method}::promoted[0]{args}) -> "
                    f"[return: bb1, unwind continue]; }} bb1: {{ {copy}return; }}"):
            raise ValueError(f"Unexpected SLH dispatch: {call}")
    if expected:
        raise ValueError(f"Missing expanded SLH dispatch: {expected}")
    return "\n".join(f"def SlhDsa{name} : Nat × Nat × Nat × Nat := ({', '.join(sizes)})"
                     for name, *sizes, _ in rows)


def algorithm(src):
    main = src["algorithm"]
    require(main, "fn indices(&self,r:&[u8],pk:&[u8],msg:&[u8],ctx:&[u8])",
            "fn public_root(&self,sk_seed:&[u8],pk_seed:&[u8])",
            "fn top_tree_cache_len(&self)->usize",
            "fn prepare_top_tree(&self,sk:&[u8],nodes:&mut [u8])->bool",
            """fn sign(&self,sk:&[u8],msg:&[u8],ctx:&[u8],opt_rand:Option<&[u8]>,
                       signature:&mut [u8],top_nodes:Option<&[u8]>,)""",
            "fn verify(&self,pk:&[u8],msg:&[u8],ctx:&[u8],signature:&[u8])")
    bodies = {name: code for name, _, code in functions(main)}
    if tokens(bodies["indices"]) != tokens("""
        let tree_bits=(self.layers-1)*self.xmss_height;
        let md_bytes=(self.fors_trees*self.fors_height).div_ceil(8);
        let tree_bytes=tree_bits.div_ceil(8);
        let size=md_bytes+tree_bytes+self.xmss_height.div_ceil(8);
        let mut digest=[0;49];
        hash::message(r,pk,msg,ctx,&mut digest[..size]);
        let (md,rest)=digest[..size].split_at(md_bytes);
        let (tree,leaf)=rest.split_at(tree_bytes);
        let mut fors=[0;35];
        for (i,slot) in fors[..self.fors_trees].iter_mut().enumerate() {
            let start=i*self.fors_height;
            *slot=(start..start+self.fors_height).fold(i,|v,bit| {
                (v<<1)|usize::from(md[bit/8]>>(7-bit%8)&1)
            });
        }
        Indices { fors,tree:index(tree,tree_bits),leaf:index(leaf,self.xmss_height) as usize, }"""):
        raise ValueError("Unexpected SLH index split")
    if tokens(bodies["ascend"]) != tokens("self.leaf=self.tree as usize & ((1<<height)-1); self.tree>>=height;"):
        raise ValueError("Unexpected SLH index transition")
    if tokens(bodies["public_root"]) != tokens("""
        assert_eq!(sk_seed.len(),N);
        assert_eq!(pk_seed.len(),N);
        let hashes=Hashes::new(pk_seed);
        let addr=Address::new(self.layers-1,0);
        hashes.build(addr.domain(TREE,0),self.xmss_height,0,&mut [],|i| {
            hashes.wots_leaf(addr,i,sk_seed,None)
        })"""):
        raise ValueError("Unexpected SLH public root construction")
    if tokens(bodies["top_tree_cache_len"]) != tokens("((2<<self.xmss_height)-2)*N") or (
        tokens(bodies["prepare_top_tree"]) != tokens("""
        let sk_seed=&sk[..N];
        let (pk_seed,root)=sk[2*N..].split_at(N);
        let hashes=Hashes::<N>::new(pk_seed);
        let addr=Address::new(self.layers-1,0);
        let tree=addr.domain(TREE,0);
        let mut count=1<<self.xmss_height;
        let (mut children,mut rest)=nodes.split_at_mut(count*N);
        for (i,leaf) in children.chunks_exact_mut(N).enumerate() {
            leaf.copy_from_slice(&hashes.wots_leaf(addr,i,sk_seed,None));
        }
        for level in 1..self.xmss_height {
            count>>=1;
            let (parents,remaining)=rest.split_at_mut(count*N);
            for (i,(pair,parent)) in children.chunks_exact(2*N)
                    .zip(parents.chunks_exact_mut(N)).enumerate() {
                let (left,right)=pair.split_at(N);
                parent.copy_from_slice(&hashes.parent(tree.position(level,i),left,right));
            }
            children=parents;
            rest=remaining;
        }
        let (left,right)=children.split_at(N);
        hashes.parent(tree.position(self.xmss_height,0),left,right)==root""")
    ):
        raise ValueError("Unexpected SLH top tree construction")
    require(main, "const WOTS_BYTES:usize=(2*N+3)*N;",
            "fn fors_bytes(&self)->usize { self.fors_trees*(self.fors_height+1)*N }",
            "fn xmss_bytes(&self)->usize { Self::WOTS_BYTES+self.xmss_height*N }",
            "fn signature_len(&self)->usize { N+self.fors_bytes()+self.layers*self.xmss_bytes() }")
    # No skipped statements before the guard, between slice writes, or after
    # the last layer. In particular a prepended write must not be accepted.
    if tokens(bodies["sign"]) != tokens("""
        if ctx.len()>255 || sk.len()!=4*N || signature.len()!=self.signature_len() { return false; }
        let (private,pk)=sk.split_at(2*N);
        let (sk_seed,prf)=private.split_at(N);
        let pk_seed=&pk[..N];
        let random=opt_rand.unwrap_or(pk_seed);
        if random.len()!=N { return false; }
        let (r,rest)=signature.split_at_mut(N);
        let (fors,hypertree)=rest.split_at_mut(self.fors_bytes());
        hash::message(prf,random,msg,ctx,r);
        let mut path=self.indices(r,pk,msg,ctx);
        let hashes=Hashes::<N>::new(pk_seed);
        #[cfg(all(test,target_arch="x86_64",target_feature="sse2"))]
        let fors_start=fors::begin();
        let addr=Address::new(0,path.tree);
        let tree=addr.domain(FORS_TREE,path.leaf);
        let secret=addr.domain(FORS_PRF,path.leaf);
        let mut roots=hashes.start(addr.domain(FORS_ROOTS,path.leaf));
        #[cfg(all(target_arch="x86_64",target_feature="sse2"))]
        let leaves={
            #[cfg(test)] let enabled=fors::batched();
            #[cfg(not(test))] let enabled=true;
            enabled.then(|| fors::Leaves::new(&hashes,sk_seed,tree,secret))
        };
        for (&target,part) in path.fors.iter().zip(fors.chunks_exact_mut((1+self.fors_height)*N)){
            let (selected,auth)=part.split_at_mut(N);
            #[cfg(all(target_arch="x86_64",target_feature="sse2"))]
            if let Some(leaves)=&leaves {
                roots.update(&leaves.build(self.fors_height,target,selected,auth));
                continue;
            }
            let root=hashes.build(tree,self.fors_height,target,auth,|i| {
                let mut value=hashes.node(secret.position(0,i),sk_seed);
                if i==target { selected.copy_from_slice(&value); }
                let leaf=hashes.node(tree.position(0,i),&value);
                value.zeroize();
                leaf
            });
            roots.update(&root);
        }
        let mut node:[u8;N]=finish(roots);
        #[cfg(all(test,target_arch="x86_64",target_feature="sse2"))]
        fors::end(fors_start);
        for (layer,part) in hypertree.chunks_exact_mut(self.xmss_bytes()).enumerate() {
            let (sig,auth)=part.split_at_mut(Self::WOTS_BYTES);
            let addr=Address::new(layer,path.tree); let digits=wots::digits(&node);
            if let Some(mut nodes)=top_nodes.filter(|_| layer==self.layers-1) {
                hashes.wots_leaf(addr,path.leaf,sk_seed,Some((digits.as_slice(),sig)));
                let mut index=path.leaf;
                let mut count=1<<self.xmss_height;
                for sibling in auth.chunks_exact_mut(N) {
                    sibling.copy_from_slice(&nodes[(index^1)*N..][..N]);
                    nodes=&nodes[count*N..];
                    count>>=1;
                    index>>=1;
                }
                break;
            }
            node=hashes.build(addr.domain(TREE,0),self.xmss_height,path.leaf,auth,|i| {
                let sign=(i==path.leaf).then_some((digits.as_slice(),&mut *sig));
                hashes.wots_leaf(addr,i,sk_seed,sign)
            },);
            path.ascend(self.xmss_height);
        }
        true"""):
        raise ValueError("Unexpected SLH signing flow")
    if tokens(bodies["verify"]) != tokens("""
        if ctx.len()>255 || pk.len()!=2*N || signature.len()!=self.signature_len() { return false; }
        let (r,rest)=signature.split_at(N);
        let (fors,hypertree)=rest.split_at(self.fors_bytes());
        let mut path=self.indices(r,pk,msg,ctx);
        let hashes=Hashes::<N>::new(&pk[..N]);
        let addr=Address::new(0,path.tree);
        let tree=addr.domain(FORS_TREE,path.leaf);
        let mut roots=hashes.start(addr.domain(FORS_ROOTS,path.leaf));
        let stride=(1+self.fors_height)*N;
        let indices=&path.fors[..self.fors_trees];
        #[cfg(all(target_arch="x86_64",target_feature="sse2"))]
        let (indices,fors)={
            use lean_keccak_lanes::WIDTH;
            let (groups,tail)=indices.as_chunks::<WIDTH>();
            let mut paths=fors.chunks_exact(WIDTH*stride);
            for (group,parts) in groups.iter().zip(&mut paths) {
                let batch=hashes.fors_roots(tree,group,parts,self.fors_height);
                roots.update(batch.as_flattened());
            }
            (tail,paths.remainder())
        };
        for (&target,part) in indices.iter().zip(fors.chunks_exact(stride)) {
            let (selected,auth)=part.split_at(N);
            let leaf=hashes.node(tree.position(0,target),selected);
            roots.update(&hashes.climb(tree,target,leaf,auth));
        }
        let mut node=finish(roots);
        for (layer,part) in hypertree.chunks_exact(self.xmss_bytes()).enumerate() {
            let (sig,auth)=part.split_at(Self::WOTS_BYTES);
            let addr=Address::new(layer,path.tree);
            let leaf=hashes.wots_recover(addr,path.leaf,&node,sig);
            node=hashes.climb(addr.domain(TREE,0),path.leaf,leaf,auth);
            path.ascend(self.xmss_height);
        } node==pk[N..]"""):
        raise ValueError("Unexpected SLH verifier body")

    require(src["hash"], """let mut bytes=[0;32];
        bytes[..4].copy_from_slice(&(layer as u32).to_be_bytes());
        bytes[8..16].copy_from_slice(&tree.to_be_bytes()); Self(bytes)""",
        """self.0[16..20].copy_from_slice(&kind.to_be_bytes());
        self.0[20..24].copy_from_slice(&(key_pair as u32).to_be_bytes());
        self.0[24..].fill(0); self""",
        """self.0[24..28].copy_from_slice(&(height_or_chain as u32).to_be_bytes());
        self.0[28..].copy_from_slice(&(index_or_step as u32).to_be_bytes()); self""",
        """fn message(first:&[u8],second:&[u8],msg:&[u8],ctx:&[u8],out:&mut [u8]) {
        let mut hash=Shake256::default(); hash.update(first); hash.update(second);
        hash.update(&[0,ctx.len() as u8]); hash.update(ctx); hash.update(msg);
        hash.finalize_xof_into(out); }""",
        "Shake256::default().chain(pk_seed)", "self.0.clone().chain(addr.0)",
        "finish(self.start(addr).chain(value))", "finish(self.start(addr).chain(left).chain(right))")
    require(src["tree"], "const MAX_HEIGHT:usize=14;",
        """fn build(&self,tree:Address,height:usize,target:usize,auth:&mut [u8],
                    mut leaf:impl FnMut(usize)->[u8;N],)->[u8;N] {
        let mut stack=[[0;N];MAX_HEIGHT+1];
        let start=(target>>height)<<height;
        for i in start..start+(1<<height) {
            let mut node=leaf(i);
            let mut index=i;
            let mut level=0;
            while level<height && index&1==1 {
                index>>=1;
                let left=&stack[level];
                if !auth.is_empty() && index==target>>(level+1) {
                    let sibling=if (target>>level)&1==0 { &node } else { left };
                    auth[level*N..][..N].copy_from_slice(sibling);
                }
                level+=1;
                node=self.parent(tree.position(level,index),left,&node);
            }
            stack[level]=node;
        }
        stack[height] }""",
        """fn climb(&self,tree:Address,mut index:usize,mut node:[u8;N],auth:&[u8],)->[u8;N] {
        for (level,sibling) in auth.chunks_exact(N).enumerate() {
            let (left,right)=if index&1==0 {(node.as_slice(),sibling)} else {(sibling,node.as_slice())};
            index>>=1; node=self.parent(tree.position(level+1,index),left,right);
        } node }""")
    require(src["fors"], """
        let paths=paths.as_chunks::<N>().0;
        let read=|lane:usize,level:usize| paths[lane*(height+1)+level];
        let mut nodes=array::from_fn(|lane| read(lane,0));
        self.short_nodes(indices.map(|i| tree.position(0,i)),&mut nodes);
        for level in 1..=height {
            let mut right=array::from_fn(|lane| read(lane,level));
            for lane in 0..WIDTH {
                if indices[lane]>>(level-1)&1!=0 {core::mem::swap(&mut nodes[lane],&mut right[lane]);}
            }
            self.short_hashes(indices.map(|i| tree.position(level,i>>level)),&mut nodes,Some(&right),);
        }
        nodes }""",
        "self.prf.position(0,first+lane)", "self.tree.position(0,first+lane)",
        """fn build(&self,height:usize,target:usize,selected:&mut [u8],auth:&mut [u8],)->[u8;N] {
        let mut cache=[[0;N];WIDTH];
        let start=(target>>height)<<height;
        let end=start+(1<<height);
        self.hashes.build(self.tree,height,target,auth,|i| {
            let lane=(i-start)%WIDTH;
            if lane==0 {
                let count=(end-i).min(WIDTH);
                self.group(i,&mut cache[..count],target,selected);
            }
            cache[lane]
        }) }""")
    require(src["wots"], """let (hi,lo)=(byte>>4,byte&15);
        out[2*i]=hi; out[2*i+1]=lo; checksum+=u16::from(30-hi-lo); }
        let end=2*msg.len(); out[end]=(checksum>>8) as u8;
        out[end+1]=(checksum>>4) as u8 & 15; out[end+2]=checksum as u8 & 15;""",
        """for step in steps { let mut hash=self.start(addr.position(chain,step.into()));
            hash.update(value); hash.finalize_xof_into(value); }""",
        """let prf=addr.domain(WOTS_PRF,key); let hash=addr.domain(WOTS_HASH,key);
        let mut ends=self.start(addr.domain(WOTS_PK,key)); let chains=2*N+3;""",
        "prf.position(start+i,0)", "hash.position(start+i,step)", "ends.update(value);",
        "self.node(prf.position(i,0),sk_seed)",
        "self.walk(hash,i,0..start,&mut value); sig[i*N..][..N].copy_from_slice(&value);",
        "self.walk(hash,i,start..15,&mut value); ends.update(&value);",
        """let chains=signature.as_chunks::<N>().0; let lengths=digits(msg);
        let hash=addr.domain(WOTS_HASH,key); let mut ends=self.start(addr.domain(WOTS_PK,key));""",
        "let tail=0;", "const WINDOW:usize=16; let windows=chains.as_chunks::<WINDOW>().0;",
        "let start=window*WINDOW; let mut steps=lengths.as_chunks::<WINDOW>().0[window];",
        "active.map(|j| hash.position(start+j,steps[j].into()))", "nodes[j]=value; steps[j]+=1;",
        """for &j in &active[..count] {self.walk(hash,start+j,steps[j]..15,&mut nodes[j]);}
        ends.update(nodes.as_flattened()); } windows.len()*WINDOW };
        for (i,mut value) in chains.iter().copied().enumerate().skip(tail) {
            self.walk(hash,i,lengths[i]..15,&mut value); ends.update(&value);
        } finish(ends) }""")


def translate(src, mir):
    wrapper(src["lib"])
    algorithm(src)
    params = dispatch(src["params"], mir)
    # The verifier runs on arbitrary slices. Check the two early guards
    # and the full-width comparison in release MIR as well as the source.
    verify = blocks(body(mir, r"fn algorithm::<impl at [^>]+>::verify\("))
    limits = re.match(r"bb0: \{\n_7 = PtrMetadata\(copy _4\);\n_6 = Gt\(move _7, const (\d+)_usize\);\n"
                      r"switchInt\(move _6\) -> \[0: bb2, otherwise: bb1\];\n\}\nbb1: \{\ngoto -> bb6;\n\}\n"
                      r"bb2: \{\n_9 = PtrMetadata\(copy _2\);\n_10 = Mul\(const (\d+)_usize, const N\);\n"
                      r"_8 = Ne\(copy _9, move _10\);\nswitchInt\(move _8\) -> \[0: bb4, otherwise: bb3\];", verify)
    if not limits or "bb6: {\n_0 = const false;" not in verify or "_0 = raw_eq::<[u8; N]>" not in verify:
        raise ValueError("Unexpected SLH verifier MIR")
    random = blocks(body(mir, r"fn <impl at [^>]+>::randomized_into\("))
    guard = re.match(r"bb0: \{\n_8 = PtrMetadata\(copy _3\);\n_7 = Gt\(move _8, const (\d+)_usize\);\n"
                     r"switchInt\(move _7\) -> \[0: bb2, otherwise: bb1\];", random)
    if not guard:
        raise ValueError("Missing SLH context guard before RNG access")
    domains = dict(re.findall(r"^const (\w+): u32 = (\d+);", src["algorithm"] + src["wots"], re.M))
    if len(domains) != 7:
        raise ValueError("Expected all seven SHAKE address domains")
    return f"""module
public import Dsa.Native.Slh
public import Dsa.Slh
@[expose] public section
namespace Dsa.Native.RustSlhApi
open LeanCrypto

def tree : Nat := {domains["TREE"]}
def forsTree : Nat := {domains["FORS_TREE"]}
def forsRoots : Nat := {domains["FORS_ROOTS"]}
def forsPrf : Nat := {domains["FORS_PRF"]}
def wotsHash : Nat := {domains["WOTS_HASH"]}
def wotsPk : Nat := {domains["WOTS_PK"]}
def wotsPrf : Nat := {domains["WOTS_PRF"]}

def message (first second msg ctx : Bytes) : Bytes :=
  first ++ second ++ (0 :: ctx.length.toUInt8 :: (ctx ++ msg))

def fields (p : SlhParams) (digest : Bytes) :=
  let md := (p.forsTrees * p.forsHeight + 7) / 8
  let t := ((p.layers - 1) * p.xmssHeight + 7) / 8
  let rest := digest.drop md
  (digest.take md, rest.take t, rest.drop t)

{params}

def verifierGuard (p : SlhParams) (pk ctx sig : Bytes) : Bool :=
  !({limits[1]} < ctx.length || pk.length != {limits[2]} * p.n || sig.length != RustSlh.signatureLen p)

def layerSplit (n : Nat) (row : Bytes) :=
  let offset := (2*n+3)*n
  (row.take offset, row.drop offset)

def ascend (width height tree : Nat) :=
  (tree >>> height, tree % 2^width &&& (2^height-1))

def climb {{α : Type}} (parent : Nat → Nat → α × α → α) : Nat → Nat → α → List α → α
  | _, _, node, [] => node
  | level, i, node, sibling :: path =>
    let pair := if i &&& 1 = 0 then (node,sibling) else (sibling,node)
    climb parent (level+1) (i >>> 1) (parent (level+1) (i >>> 1) pair) path

def compareRoot {{n : Nat}} (node : Field n) (pk : Bytes) := node.toList == pk.drop n

def cacheLen (p : SlhParams) : Nat := (2 * 2^p.xmssHeight - 2) * p.n

/-- Keep all rows except the final root. Each pair feeds one addressed parent. -/
def prepareRows {{α : Type}} (parent : Nat → Nat → α × α → α) (empty : α) :
    Nat → Nat → Nat → List α → List α × α
  | 0, _, _, row => ([], row.headD empty)
  | d+1, level, count, row =>
    let next := (List.range (count/2)).map fun i =>
      parent (level+1) i (row.getD (2*i) empty, row.getD (2*i+1) empty)
    let out := prepareRows parent empty d (level+1) (count/2) next
    (row ++ out.1, out.2)

def cachedPath {{n : Nat}} (empty : Field n) : Nat → Nat → Nat → Bytes → List (Field n)
  | 0, _, _, _ => []
  | d+1, count, i, nodes =>
    let sibling := (nodes.drop ((i ^^^ 1) * n)).take n
    (parse n sibling).getD empty :: cachedPath empty d (count/2) (i/2) (nodes.drop (count*n))

/-- Copy contiguous rows, exposing any untouched suffix to the proof. -/
def copyRows : Bytes → List Bytes → Bytes
  | dst, [] => dst
  | dst, row :: rest => row ++ copyRows (dst.drop row.length) rest

/-- The wrapper checks the length before calling the builder. Its final
comparison can still fail after all the public cache rows are written. -/
def prepareInto (p : SlhParams) (dst root : Bytes)
    (build : Unit → List (Field p.n) × Field p.n) : Option Bytes × Bytes :=
  if dst.length ≠ cacheLen p then (none, dst)
  else
    let (rows, computed) := build ()
    let saved := copyRows dst (rows.map Vector.toList)
    (if computed.toList = root then some saved else none, saved)

/-- None records rejection without any destination writes. The secret and
randomizer have the fixed widths supplied by the two public entry points. -/
def writeInto (p : SlhParams) (ctx dst : Bytes)
    (parts : Unit → Field p.n × List Bytes × List Bytes) : Option Bytes :=
  if 255 < ctx.length ∨ dst.length ≠ RustSlh.signatureLen p then none
  else
    let (r, fs, xs) := parts ()
    let rest := dst.drop p.n
    let k := p.forsTrees * (p.forsHeight + 1) * p.n
    some (r.toList ++ (copyRows (rest.take k) fs ++ copyRows (rest.drop k) xs))

def randomizedWrite {{E : Type}} (p : SlhParams) (ctx dst : Bytes)
    (rng : (size : Nat) → Except E (Field size)) (sign : Field p.n → Option Bytes) :
    Option Nat × Option Bytes :=
  if {guard[1]} < ctx.length ∨ dst.length ≠ RustSlh.signatureLen p then (none, none)
  else (some p.n, match rng p.n with
    | .error _ => none
    | .ok r => sign r)

open Dsa.Slh
variable {{n w : Nat}} {{Sig E : Type}} (b : Engine n w Sig Unit)

def newKey (seed prf pkSeed : Field n) : Bytes :=
  seed.toList ++ prf.toList ++ pkSeed.toList ++ (b.root seed pkSeed).toList

def publicKey (sk : Secret n) := sk.toList.drop (2 * n)
def exportBytes (bytes : Field n) := bytes.toList
def debugKey (_ : Secret n) := "SigningKey {{ .. }}"

def importBytes (len : Nat) (bytes : Bytes) : Except Unit (Field len) :=
  match parse len bytes with
  | .some v => .ok v
  | .none => .error ()

def checkedImport (n : Nat) (root : Bytes → Bytes → Bytes) (raw : Bytes) : Option (Secret n) :=
  match parse (4 * n) raw with
  | none => none
  | some sk =>
    let pk := publicKey sk
    if pk.drop n = root (sk.toList.take n) (pk.take n) then some sk else none

def signInto (sk : Secret n) (msg ctx : Bytes) (random : Option (Field n))
    (len : Nat) : Except Unit (Field w) :=
  if 255 < ctx.length ∨ len ≠ w then .error ()
  else (b.sign sk (0 :: ctx.length.toUInt8 :: (ctx ++ msg)) (random.getD (pkSeed sk))).map
    b.sigs.encode

def randomizedInto (sk : Secret n) (msg ctx : Bytes)
    (rng : (size : Nat) → Except E (Field size)) (len : Nat) :
    Option Nat × Except Unit (Field w) :=
  if {guard[1]} < ctx.length ∨ len ≠ w then (none, .error ())
  else (some n, match rng n with
    | .error _ => .error ()
    | .ok r => signInto b sk msg ctx (some r) len)

def verify (pk : Public n) (msg ctx sig : Bytes) :=
  if 255 < ctx.length ∨ sig.length ≠ w then false
  else (b.sigs.read sig).any (b.verify pk (0 :: ctx.length.toUInt8 :: (ctx ++ msg)))

end Dsa.Native.RustSlhApi
"""


def bindings(crate, mir):
    paths = ("lib", "params", "algorithm", "algorithm/hash", "algorithm/tree",
             "algorithm/wots", "algorithm/fors")
    src = {name.split("/")[-1]: (crate / (name + ".rs")).read_text(encoding="utf-8")
           for name in paths}
    result = translate(src, mir)
    # Bypass the input hashes here so these controls test the translation itself.
    # Exercise the promoted constant in release MIR, keeping all key widths
    # and the declared parameter table intact.
    head, marker, tail = mir.partition("const <params::Shake256s as sealed::Algorithm>::public_root::promoted[0]")
    changed_mir = head + marker + tail.replace("const algorithm::SHAKE256S;", "const algorithm::SHAKE256F;", 1)
    try:
        dispatch(src["params"], changed_mir)
    except ValueError as error:
        if str(error) != "Wrong SLH table for Shake256s::public_root":
            raise
    else:
        raise ValueError("SLH wrong public_root dispatch was accepted")

    for path, before, after in (
        ("lib", "P::public_root(&key.0[..n]", "P::public_root(&key.0[n..2 * n]"),
        ("algorithm", "if i == target {", "if i != target {"),
        ("tree", "auth[level * N..]", "auth[(level + 1) * N..]"),
        ("lib", "if nodes.len() != Self::TOP_TREE_CACHE_LEN",
         "nodes.fill(0); if nodes.len() != Self::TOP_TREE_CACHE_LEN"),
        ("lib", "if context.len() > 255 || output.len()",
         "rng.try_fill_bytes(&mut [0; 1]).map_err(|_| Error::new())?; if context.len() > 255 || output.len()"),
        ("algorithm", "if ctx.len() > 255 || sk.len()", "signature.fill(0); if ctx.len() > 255 || sk.len()"),
        ("lib", "P::verify(&self.0, message, context", "P::verify(&self.0, context, message"),
        ("lib", "computed.as_slice() != root", "computed.as_slice() == root"),
        ("hash", "bytes[8..16]", "bytes[4..12]"),
        ("tree", "level + 1, index), left, right", "level + 1, index), right, left"),
        ("algorithm", "part.split_at(Self::WOTS_BYTES)", "part.split_at(Self::WOTS_BYTES + N)"),
        ("algorithm", "node == pk[N..]", "node[..N - 1] == pk[N..2 * N - 1]"),
        ("algorithm", "tree.position(level, i), left, right", "tree.position(level, i), right, left"),
        ("algorithm", "nodes[(index ^ 1) * N..]", "nodes[index * N..]"),
    ):
        if src[path].count(before) != 1:
            raise ValueError(f"Stale SLH negative control: {before}")
        changed = {**src, path: src[path].replace(before, after)}
        try:
            if path == "lib":
                wrapper(changed["lib"])
            else:
                algorithm(changed)
        except ValueError as error:
            if before.startswith(("part.split_at", "node ==")) and str(error) != "Unexpected SLH verifier body":
                raise
            continue
        raise ValueError(f"SLH negative control was accepted: {after}")
    return result
