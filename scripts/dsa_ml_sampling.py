"""Reviewed Rust syntax for the ML-DSA stream and matrix proof boundaries."""

import re

from check_lean_library import mutate
from dsa_slh_wrapper import require, tokens


def method(src, name, expected):
    # Only these simple Rust functions are accepted. Anchor the closing brace
    # to the method indentation so extra writes or early exits cannot hide.
    bodies = re.findall(r"^( *)(?:pub\(\w+\) )?fn " + name +
                        r"\b[^\n{]*\{\n(.*?)^\1\}", src, re.M | re.S)
    if len(bodies) != 1 or tokens(bodies[0][1]) != tokens(expected):
        raise ValueError(f"unexpected ML-DSA sampler {name}")


def sampler(module, src, claims):
    def checked(name, theorem, expected):
        method(src, name, expected)
        claims.append((f"ml-dsa/src/native/{module}.rs", name, "Dsa.Native.MlSampling." + theorem))
    return checked


def scalar(poly, claims):
    require(poly, """
        #[cfg(all(feature="shared-shake",any(test,not(all(target_arch="x86_64",target_feature="sse2")))))]
        use lean_shake::Shake128;
        #[cfg(feature="shared-shake")] use lean_shake::Shake256;
        #[cfg(all(not(feature="shared-shake"),any(test,not(all(target_arch="x86_64",target_feature="sse2")))))]
        use shake::Shake128;
        #[cfg(not(feature="shared-shake"))] use shake::Shake256;
    """, """
        #[cfg(any(test,not(all(target_arch="x86_64",target_feature="sse2"))))]
        pub(crate) fn uniform
    """)
    checked = sampler("polynomial", poly, claims)
    checked("seeded_xof", "nonce", """
        let mut xof=Shake256::default(); xof.update(seed);
        xof.update(&nonce.to_le_bytes()); xof.finalize_xof()
    """)
    checked("uniform", "uniform", """
        let mut xof=Shake128::default(); xof.update(rho); xof.update(&[col,row]);
        let mut reader=xof.finalize_xof(); let mut poly=Self::ZERO; let mut j=0;
        let mut block=[0;168];
        loop { reader.read(&mut block);
            for &[lo,mid,hi] in block.as_chunks::<3>().0 {
                let x=i32::from_le_bytes([lo,mid,hi&0x7f,0]);
                if x<Q { poly.0[j]=x; j+=1; if j==N {return poly;} }
            }
        }
    """)
    checked("sample_eta", "eta_stream", """
        let mut reader=seeded_xof(seed,nonce); let mut poly=Self::ZERO; let mut j=0;
        let mut block=Zeroizing::new([0;136]); let limit=if eta==2 {15} else {9};
        loop { reader.read(&mut block[..]);
            for &byte in &*block { for x in [byte&15,byte>>4] {
                if x<limit {
                    let x=i32::from(x);
                    let c=if eta==2 {x-(!((x-5)>>31)&5)-(!((x-10)>>31)&5)} else {x};
                    poly.0[j]=canonical(eta-c); j+=1; if j==N {return poly;}
                }
            }}
        }
    """)
    checked("sample_mask", "mask_stream", """
        let bits=gamma1.ilog2()+1; let mask=(1u32<<bits)-1;
        let mut packed=Zeroizing::new([0;640]); let bytes=&mut packed[..32*bits as usize];
        seeded_xof(seed,nonce).read(bytes); let mut bytes=bytes.iter();
        let mut poly=Self::ZERO; let mut pending=Zeroizing::new(0u32); let mut count=0;
        for c in &mut poly.0 {
            while count<bits {
                *pending|=u32::from(*bytes.next().expect("fixed mask width"))<<count;
                count+=8;
            }
            *c=canonical(gamma1-(*pending&mask) as i32); *pending>>=bits; count-=bits;
        }
        poly
    """)
    checked("challenge", "challenge_bytes", """
        let mut xof=Shake256::default(); xof.update(seed); let mut reader=xof.finalize_xof();
        let mut signs=[0;8]; reader.read(&mut signs); let mut signs=u64::from_le_bytes(signs);
        let mut poly=Self::ZERO; let mut byte=[0];
        for i in (N-tau)..N {
            reader.read(&mut byte);
            while usize::from(byte[0])>i {reader.read(&mut byte);}
            let j=usize::from(byte[0]); poly.0[i]=poly.0[j];
            poly.0[j]=canonical(1-2*(signs as i32&1)); signs>>=1;
        }
        poly
    """)


def batches(batch, claims):
    require(batch, "use lean_keccak_lanes::{WIDTH, Word, permute};")
    if "const RATE: usize = 168;" not in batch:
        raise ValueError("unexpected matrix rate")
    checked = sampler("matrix_batch", batch, claims)
    checked("expand", "matrix", """
        for start in (0..K*L).step_by(WIDTH) {
            let width=WIDTH.min(K*L-start);
            let mut state=[Word::new([0;WIDTH]);25];
            for (word,bytes) in state.iter_mut().zip(rho.as_chunks::<8>().0) {
                *word=Word::new([u64::from_le_bytes(*bytes);WIDTH]);
            }
            state[4]=Word::new(core::array::from_fn(|lane| {
                let index=start+lane; let (row,col)=(index/L,index%L);
                u64::from_le_bytes([col as u8,row as u8,0x1f,0,0,0,0,0])
            }));
            state[RATE/8-1]=Word::new([1<<63;WIDTH]);
            let mut counts=[N;WIDTH]; counts[..width].fill(0);
            loop {
                permute(&mut state); let mut blocks=[[0;RATE];WIDTH];
                for (j,word) in state[..RATE/8].iter().enumerate() {
                    for (block,value) in blocks.iter_mut().zip(word.to_array()) {
                        block[j*8..(j+1)*8].copy_from_slice(&value.to_le_bytes());
                    }
                }
                for (lane,(block,count)) in blocks.iter().zip(&mut counts).take(width).enumerate() {
                    let index=start+lane;
                    fill(&mut matrix[index/L][index%L],count,block);
                }
                if counts.iter().all(|&count|count==N) {break;}
            }
        }
    """)
    checked("fill", "refills", """
        for &[lo,mid,hi] in block.as_chunks::<3>().0 {
            if *count==N {break;}
            let x=i32::from_le_bytes([lo,mid,hi&0x7f,0]);
            if x<Q {poly.0[*count]=x; *count+=1;}
        }
    """)


def sampling(root):
    src = root / "crates/ml-dsa/src/native"
    poly = (src / "polynomial.rs").read_text(encoding="utf-8")
    batch = (src / "matrix_batch.rs").read_text(encoding="utf-8")
    claims = []
    scalar(poly, claims)
    for name, before, after in [
        ("seeded_xof", "nonce.to_le_bytes()", "nonce.to_be_bytes()"),
        ("sample_eta", "reader.read(&mut block[..]);",
         "seeded_xof(seed, nonce).read(&mut block[..]);"),
        ("challenge", "reader.read(&mut byte);\n            while",
         "byte[0] = signs as u8;\n            while"),
    ]:
        changed = mutate(poly, before, after)
        try:
            scalar(changed, [])
        except ValueError as error:
            if str(error) != f"unexpected ML-DSA sampler {name}":
                raise
        else:
            raise ValueError(f"accepted {name} reader mutation")
    batches(batch, claims)
    require((src / "mod.rs").read_text(encoding="utf-8"),
            '#[cfg(all(target_arch="x86_64",target_feature="sse2"))] mod matrix_batch;')
    algorithm = (src / "algorithm.rs").read_text(encoding="utf-8")
    dispatch = """
        #[cfg(all(target_arch="x86_64",target_feature="sse2"))] {
            let mut matrix=[const{[const{Poly::ZERO};L]};K];
            super::matrix_batch::expand(rho,&mut matrix); matrix
        }
        #[cfg(not(all(target_arch="x86_64",target_feature="sse2")))] {
            array::from_fn(|row|array::from_fn(|col|Poly::uniform(rho,row as u8,col as u8)))
        }
    """
    method(algorithm, "matrix", dispatch)
    claims.append(("ml-dsa/src/native/algorithm.rs", "matrix", "Dsa.Native.MlMatrix.selected_eq"))
    claims.append(("ml-dsa/src/native/matrix_batch.rs", "expand", "Dsa.Native.MlMatrix.matrix_eq"))
    inverted = mutate(algorithm, '#[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]',
                      '#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]')
    try:
        method(inverted, "matrix", dispatch)
    except ValueError as error:
        if str(error) != "unexpected ML-DSA sampler matrix":
            raise
    else:
        raise ValueError("accepted inverted scalar matrix guard")
    lanes = (root / "crates/keccak-lanes/src/lib.rs").read_text(encoding="utf-8")
    if (tokens("""
        #[cfg(not(target_feature="avx2"))] pub const WIDTH:usize=2;
        #[cfg(target_feature="avx2")] pub const WIDTH:usize=4;
    """) not in tokens(lanes) or "pub(crate) const N: usize = 256;" not in poly):
        raise ValueError("unexpected matrix dimensions")
    for before, after in [("col as u8, row as u8", "row as u8, col as u8"),
                          ("count, block);", "&mut counts[0], block);")]:
        try:
            batches(batch.replace(before, after), [])
        except ValueError:
            continue
        raise ValueError(f"accepted matrix mutation: {after}")
    return claims
