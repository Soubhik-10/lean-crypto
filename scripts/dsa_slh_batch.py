"""Recognize the SIMD kernels and scalar tails used by the native SLH proofs."""
import re

from check_lean_library import mutate
from dsa_slh_wrapper import require, tokens


def translate(src):
    claims = []
    vector = 'all(target_arch="x86_64",target_feature="sse2")'
    require(src["hash"], f'#[cfg({vector})] use lean_keccak_lanes::{{WIDTH,Word,permute}};', """
        #[cfg(feature="shared-shake")] use lean_shake::{ExtendableOutput,Shake256,Update};
        #[cfg(not(feature="shared-shake"))] use shake::{ExtendableOutput,Shake256,Update};
    """, f'#[cfg({vector})] #[inline(never)] pub(super) fn short_nodes',
        f'#[cfg({vector})] #[inline(always)] pub(super) fn short_hashes')
    tail = f'#[cfg(not({vector}))] let tail=0; #[cfg({vector})] let tail={{'
    require(src["wots"], tail + "use core::array; use lean_keccak_lanes::WIDTH;")
    require(src["algorithm"], f"#[cfg({vector})] mod fors;",
            f"#[cfg({vector})] let leaves={{", """
        #[cfg(test)] let enabled=fors::batched();
        #[cfg(not(test))] let enabled=true;
        enabled.then(|| fors::Leaves::new(&hashes, sk_seed, tree, secret))
    """, f"#[cfg({vector})] if let Some(leaves)=&leaves {{", """
        roots.update(&leaves.build(self.fors_height,target,selected,auth)); continue;
    """)

    def checked(module, witnesses, *operations):
        require(src[module], *operations)
        text = tokens(src[module])
        for witness, operation in zip(witnesses, operations, strict=True):
            fragment = tokens(operation)
            if text.count(fragment) != 1:
                raise ValueError(f"ambiguous SLH batch operation in {module}")
            functions = re.findall(r"\bfn (\w+)\b", text[:text.index(fragment)])
            method = functions[-1]
            ordinal = functions.count(method)
            if ordinal > 1:
                method = f"{method}#{ordinal}"
            claims.append((f"slh-dsa/src/algorithm/{module}.rs", method, "Dsa.Native.Slh." + witness))

    # The published width belongs to the same wide::Word as the permutation.
    require(src["lanes"], """
        #[cfg(not(target_feature="avx2"))] pub use wide::u64x2 as Word;
        #[cfg(target_feature="avx2")] pub use wide::u64x4 as Word;
        #[cfg(not(target_feature="avx2"))] pub const WIDTH:usize=2;
        #[cfg(target_feature="avx2")] pub const WIDTH:usize=4;
    """)
    checked("hash", ("Batch.short_hashes", "Batch.short_hashes"), """
        self.short_hashes(addresses,values,None);
    """, """
        const {assert!(N==16 || N==32)};
        let mut state=[Word::new([0;WIDTH]);25];
        let words=N/8;
        for (slot,bytes) in state.iter_mut().zip(self.1.as_chunks::<8>().0) {
            *slot=Word::new([u64::from_le_bytes(*bytes);WIDTH]);
        }
        for i in 0..4 {
            state[words+i]=Word::new(array::from_fn(|lane| {
                u64::from_le_bytes(addresses[lane].0.as_chunks::<8>().0[i])
            }));
        }
        let pack=|input:&[[u8;N];WIDTH],i:usize| {
            Word::new(array::from_fn(|lane| {
                u64::from_le_bytes(input[lane].as_chunks::<8>().0[i])
            }))
        };
        for i in 0..words { state[words+4+i]=pack(values,i); }
        let mut suffix=2*words+4;
        if let Some(right)=right {
            for i in 0..words {state[suffix+i]=pack(right,i);}
            suffix+=words;
        }
        if suffix==16 {
            state[16]=Word::new([(1<<63)|0x1f;WIDTH]);
        } else {
            state[suffix]=Word::new([0x1f;WIDTH]);
            state[16]=Word::new([1<<63;WIDTH]);
        }
        permute(&mut state);
        for (word,packed) in state[..words].iter().enumerate() {
            let mut lanes=packed.to_array();
            for (dst,output) in values.iter_mut().zip(lanes.iter()) {
                dst.as_chunks_mut::<8>().0[word]=output.to_le_bytes();
            }
            lanes.zeroize();
        }
    """)
    checked("wots", ("Batch.tails", "Schedule.leaf_eq", "Live.recover_eq"), """
        let tail=chains/WIDTH*WIDTH;
    """, """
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
        tail };
        for i in tail..chains {
            let mut value=self.node(prf.position(i,0),sk_seed);
            let mut start=0;
            if let Some((digits,sig))=&mut sign {
                start=digits[i];
                self.walk(hash,i,0..start,&mut value);
                sig[i*N..][..N].copy_from_slice(&value);
            }
            self.walk(hash,i,start..15,&mut value);
            ends.update(&value);
        }
    """, """
        let chains=signature.as_chunks::<N>().0;
        let lengths=digits(msg);
        let hash=addr.domain(WOTS_HASH,key);
        let mut ends=self.start(addr.domain(WOTS_PK,key));
    """ + tail + """
        use lean_keccak_lanes::WIDTH;
        const WINDOW:usize=16;
        let windows=chains.as_chunks::<WINDOW>().0;
        for (window,mut nodes) in windows.iter().copied().enumerate() {
            let start=window*WINDOW;
            let mut steps=lengths.as_chunks::<WINDOW>().0[window];
            let mut active=[0;WIDTH];
            let mut count=0;
            for i in 0..WINDOW {
                if steps[i]==15 {continue;}
                active[count]=i; count+=1;
                while count==WIDTH {
                    let mut values=active.map(|j| nodes[j]);
                    self.short_nodes(active.map(|j| hash.position(start+j,steps[j].into())),&mut values,);
                    count=0;
                    for (j,value) in active.into_iter().zip(values) {
                        nodes[j]=value;
                        steps[j]+=1;
                        if steps[j]<15 {active[count]=j; count+=1;}
                    }
                }
            }
            for &j in &active[..count] {self.walk(hash,start+j,steps[j]..15,&mut nodes[j]);}
            ends.update(nodes.as_flattened());
        }
        windows.len()*WINDOW };
        for (i,mut value) in chains.iter().copied().enumerate().skip(tail) {
            self.walk(hash,i,lengths[i]..15,&mut value);
            ends.update(&value);
        }
        finish(ends)
    """)
    checked("fors", ("Live.group_eq", "Schedule.group_eq", "Schedule.cached_leaf"), """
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
        nodes
    """, """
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
    """, """
        let lane=(i-start)%WIDTH;
        if lane==0 {
            let count=(end-i).min(WIDTH);
            self.group(i,&mut cache[..count],target,selected);
        }
        cache[lane]
    """)
    require(src["algorithm"], """
        #[cfg(all(target_arch="x86_64",target_feature="sse2"))]
        let (indices,fors)={ use lean_keccak_lanes::WIDTH;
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
    """)
    return claims


def check_batch(crate):
    src = {name: (crate / "src/algorithm" / (name + ".rs")).read_text(encoding="utf-8")
           for name in ("hash", "wots", "fors")}
    src["algorithm"] = (crate / "src/algorithm.rs").read_text(encoding="utf-8")
    src["lanes"] = (crate.parent / "keccak-lanes/src/lib.rs").read_text(encoding="utf-8")
    claims = translate(src)
    for name, site, replacement in (
        ("algorithm", "let enabled = true;", "let enabled = false;"),
        ("hash", "packed.to_array();", "packed.to_array(); lanes.swap(0, 1);"),
        ("hash", "2 * words + 4", "2 * words + 3"),
        ("wots", "nodes[j] = value;", "nodes[0] = value;"),
        ("wots", "active[count] = j;", "active[count] = j; count += 1;"),
        ("fors", "lane * (height + 1) + level", "lane * height + level"),
        ("fors", "values.get(lane)", "values.get(lane ^ 1)"),
        ("fors", "selected.copy_from_slice(value);", "selected.copy_from_slice(self.seed);"),
    ):
        changed = {**src, name: mutate(src[name], site, replacement)}
        try:
            translate(changed)
        except ValueError as error:
            if not str(error).startswith("Missing SLH operation:"):
                raise
            continue
        raise ValueError(f"accepted changed SLH batch operation: {site}")
    return claims
