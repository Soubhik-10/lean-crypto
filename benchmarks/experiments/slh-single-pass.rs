// Appended fixtures come from the existing top_tree_cache and signing_stack probes.
use core::{convert::Infallible, hint::black_box};
use lean_slh_dsa::{
    Shake128s, Shake256f, Shake256s, Signature, SigningKey, SlhDsaParams,
    rand_core::{TryCryptoRng, TryRng},
};
use std::time::Instant;

#[inline(never)]
fn operation<P: SlhDsaParams, const SINGLE: bool>(
    nodes: &mut [u8],
    outputs: &mut [u8],
) -> [u128; 3] {
    let mut rng = FixedEntropy(black_box(7));
    let (key, fresh);
    let start = Instant::now();
    let signer = if SINGLE {
        fresh = SigningKey::<P>::new_cached(&mut rng, nodes).unwrap();
        fresh.prepared()
    } else {
        key = SigningKey::<P>::new(&mut rng);
        key.prepare(nodes).unwrap()
    };
    let setup = start.elapsed();
    let mut first = 0;
    for (i, out) in outputs
        .chunks_exact_mut(size_of::<Signature<P>>())
        .enumerate()
    {
        signer
            .sign_with_context_into(black_box(&[i as u8; 64]), b"bench", out)
            .unwrap();
        if i == 0 {
            first = start.elapsed().as_nanos();
        }
    }
    [setup.as_nanos(), first, start.elapsed().as_nanos()]
}

fn measure<P: SlhDsaParams>(_name: &str) {
    let mut nodes = vec![0; SigningKey::<P>::TOP_TREE_CACHE_LEN];
    let mut outputs = vec![0; size_of::<Signature<P>>() * 4];
    #[cfg(signing_peaks)]
    for count in [0, 1] {
        let output = &mut outputs[..count * size_of::<Signature<P>>()];
        let mut peak = |call: fn(&mut [u8], &mut [u8]) -> [u128; 3]| {
            stack::peak(|| {
                black_box(call(&mut nodes, output));
                true
            })
        };
        println!(
            "{_name} {count} {} {}",
            peak(operation::<P, false>),
            peak(operation::<P, true>)
        );
    }
    #[cfg(code_size)]
    {
        let single = cfg!(combined) || (cfg!(both) && black_box(false));
        let call = if single {
            operation::<P, true>
        } else {
            operation::<P, false>
        };
        black_box(call(black_box(&mut nodes), black_box(&mut outputs)));
    }
    #[cfg(timings)]
    {
        let mut expected_nodes = nodes.clone();
        let mut expected_outputs = outputs.clone();
        for pair in 0..=7 {
            for single in [pair % 2 == 0, pair % 2 != 0] {
                let (cache, out) = if single {
                    (&mut nodes, &mut outputs)
                } else {
                    (&mut expected_nodes, &mut expected_outputs)
                };
                let [setup, first, four] = if single {
                    operation::<P, true>(black_box(cache), black_box(out))
                } else {
                    operation::<P, false>(black_box(cache), black_box(out))
                };
                if pair > 0 {
                    let path = if single { "combined" } else { "separate" };
                    println!("{_name},{pair},{path},{setup},{first},{four}");
                }
            }
            assert!(nodes == expected_nodes);
            assert!(outputs == expected_outputs);
        }
    }
}

fn main() {
    #[cfg(timings)]
    println!("profile,pair,path,setup_ns,first_ns,four_ns");
    measure::<Shake128s>("128s");
    measure::<Shake256s>("256s");
    measure::<Shake256f>("256f");
}
