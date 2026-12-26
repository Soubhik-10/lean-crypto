//! Native and independent reference timings over identical pure-mode workloads.

use chacha20::ChaCha20Rng;
use chacha20::rand_core::{Rng, SeedableRng};
use lean_crypto::{ml_dsa, slh_dsa};
use ml_dsa_reference::Keypair;
use std::{
    alloc::{GlobalAlloc, Layout, System},
    hint::black_box,
    process::Command,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
    time::Instant,
};

struct CountingAllocator;

static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

// SAFETY: These methods forward the original arguments to the system allocator.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Relaxed) {
            ALLOCATIONS.fetch_add(1, Relaxed);
        }
        // SAFETY: The caller supplies the allocation layout.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: The caller supplies a live system allocation and its layout.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if COUNTING.load(Relaxed) {
            ALLOCATIONS.fetch_add(1, Relaxed);
        }
        // SAFETY: The caller supplies a live system allocation and its layout.
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

struct Input {
    seed: [u8; 32],
    message: Vec<u8>,
    context: &'static [u8],
    entropy: [u8; 32],
}

fn inputs() -> [Input; 3] {
    [
        (7, 0, &b""[..]),
        (9, 32, &b"lean-crypto"[..]),
        (42, 1024, &[0xa5; 255][..]),
    ]
    .map(|(seed, length, context)| {
        let mut rng = ChaCha20Rng::from_seed([seed; 32]);
        let mut message = vec![0; length];
        let mut entropy = [0; 32];
        rng.fill_bytes(&mut message);
        rng.fill_bytes(&mut entropy);
        Input {
            seed: [seed; 32],
            message,
            context,
            entropy,
        }
    })
}

fn validate(
    native: impl AsRef<[u8]>,
    reference: impl AsRef<[u8]>,
    verify_native: impl Fn(&[u8]) -> bool,
    verify_reference: impl Fn(&[u8]) -> bool,
) {
    assert_eq!(native.as_ref(), reference.as_ref());
    assert!(verify_native(reference.as_ref()));
    assert!(verify_reference(native.as_ref()));
}

fn measure<T>(
    id: (&str, &str, usize),
    operation: &str,
    batch: usize,
    setup: impl Fn(usize) -> T,
    mut run: impl FnMut(T),
) {
    let (scheme, implementation, samples) = id;
    // Allocation counts come from an untimed pass over each workload.
    let mut allocations = [0; 3];
    for (case, count) in allocations.iter_mut().enumerate() {
        let input = setup(case);
        ALLOCATIONS.store(0, Relaxed);
        COUNTING.store(true, Relaxed);
        run(input);
        COUNTING.store(false, Relaxed);
        *count = ALLOCATIONS.load(Relaxed);
    }
    let mut timings = Vec::with_capacity(samples);
    for sample in 0..samples {
        let batch_inputs: Vec<_> = (0..batch)
            .map(|index| setup((sample * batch + index) % 3))
            .collect();
        let mut batch_inputs = batch_inputs.into_iter();
        let start = Instant::now();
        for input in batch_inputs.by_ref() {
            run(input);
        }
        timings.push(start.elapsed().as_nanos() / batch as u128);
    }
    timings.sort_unstable();
    let [a0, a1, a2] = allocations;
    println!(
        "{scheme},{implementation},{operation},{samples},{batch},{},{},{},{a0},{a1},{a2}",
        timings[samples / 2],
        timings[0],
        timings[samples - 1],
    );
}

fn time_suite<K, V, S: AsRef<[u8]>>(
    id: (&str, &str, usize),
    slow_batch: usize,
    generate: impl Fn(&Input, &mut ChaCha20Rng) -> K,
    public: impl Fn(&K) -> V,
    raw: impl Fn(&V) -> &[u8],
    import: impl Fn(&[u8]) -> V,
    operations: (
        impl Fn(&K, &Input, Option<&mut ChaCha20Rng>) -> S,
        impl Fn(&V, &Input, &[u8]) -> bool,
    ),
) {
    let (sign, verify) = operations;
    let inputs = inputs();
    let keys = inputs.each_ref().map(|case| {
        let mut rng = ChaCha20Rng::from_seed(case.seed);
        generate(case, &mut rng)
    });
    let public_keys = keys.each_ref().map(&public);
    let signatures = std::array::from_fn::<_, 3, _>(|i| sign(&keys[i], &inputs[i], None));
    for i in 0..inputs.len() {
        assert!(verify(&public_keys[i], &inputs[i], signatures[i].as_ref()));
        let imported = import(raw(&public_keys[i]));
        assert!(verify(&imported, &inputs[i], signatures[i].as_ref()));
    }

    measure(
        id,
        "keygen",
        slow_batch,
        |i| (&inputs[i], ChaCha20Rng::from_seed(inputs[i].seed)),
        |(case, mut rng)| {
            black_box(generate(black_box(case), &mut rng));
        },
    );
    measure(
        id,
        "extract",
        96,
        |i| &keys[i],
        |key| {
            black_box(public(black_box(key)));
        },
    );
    measure(
        id,
        "import",
        96,
        |i| raw(&public_keys[i]),
        |bytes| {
            black_box(import(black_box(bytes)));
        },
    );
    measure(
        id,
        "verify-prepared",
        12,
        |i| i,
        |i| {
            black_box(verify(
                black_box(&public_keys[i]),
                black_box(&inputs[i]),
                black_box(signatures[i].as_ref()),
            ));
        },
    );
    measure(
        id,
        "import-verify",
        12,
        |i| i,
        |i| {
            let key = import(black_box(raw(&public_keys[i])));
            black_box(verify(
                &key,
                black_box(&inputs[i]),
                black_box(signatures[i].as_ref()),
            ));
        },
    );
    measure(
        id,
        "sign-deterministic",
        slow_batch,
        |i| i,
        |i| {
            black_box(sign(black_box(&keys[i]), black_box(&inputs[i]), None));
        },
    );
    measure(
        id,
        "sign-hedged",
        slow_batch,
        |i| (i, ChaCha20Rng::from_seed(inputs[i].entropy)),
        |(i, mut rng)| {
            black_box(sign(
                black_box(&keys[i]),
                black_box(&inputs[i]),
                Some(&mut rng),
            ));
        },
    );
}

fn ml<P: ml_dsa::MlDsaParams, R: ml_dsa_reference::MlDsaParams>(name: &str, samples: usize) {
    let generate = |case: &Input, _: &mut _| ml_dsa::SigningKey::<P>::from_seed(&case.seed);
    let generate_reference =
        |case: &Input, _: &mut _| ml_dsa_reference::SigningKey::<R>::from_seed((&case.seed).into());
    let public_reference = |key: &ml_dsa_reference::SigningKey<R>| {
        let key = key.verifying_key();
        let encoded = key.encode();
        (key, encoded)
    };
    let sign = |key: &ml_dsa::SigningKey<P>, case: &Input, rng: Option<&mut ChaCha20Rng>| {
        match rng {
            Some(rng) => key.sign_randomized(&case.message, case.context, rng),
            None => key.sign_with_context(&case.message, case.context),
        }
        .unwrap()
    };
    let sign_reference =
        |key: &ml_dsa_reference::SigningKey<R>, case: &Input, rng: Option<&mut ChaCha20Rng>| {
            let key = key.expanded_key();
            match rng {
                Some(rng) => key.sign_randomized(&case.message, case.context, rng),
                None => key.sign_deterministic(&case.message, case.context),
            }
            .unwrap()
            .encode()
        };
    let verify = |key: &ml_dsa::VerifyingKey<P>, case: &Input, signature: &[u8]| {
        key.verify_with_context(&case.message, case.context, signature)
    };
    let verify_reference = |key: &(
        ml_dsa_reference::VerifyingKey<R>,
        ml_dsa_reference::EncodedVerifyingKey<R>,
    ),
                            case: &Input,
                            signature: &[u8]| {
        let signature = ml_dsa_reference::Signature::<R>::try_from(signature).unwrap();
        key.0
            .verify_with_context(&case.message, case.context, &signature)
    };
    for case in inputs() {
        let mut rng = ChaCha20Rng::from_seed(case.seed);
        let key = generate(&case, &mut rng);
        let reference = generate_reference(&case, &mut rng);
        let public = key.verifying_key();
        let reference_public = public_reference(&reference);
        assert_eq!(public.as_ref(), reference_public.1.as_slice());
        let mut rng = ChaCha20Rng::from_seed(case.entropy);
        let mut reference_rng = ChaCha20Rng::from_seed(case.entropy);
        let check = |sig, sig_reference| {
            validate(
                sig,
                sig_reference,
                |bytes| verify(&public, &case, bytes),
                |bytes| verify_reference(&reference_public, &case, bytes),
            );
        };
        check(
            sign(&key, &case, None),
            sign_reference(&reference, &case, None),
        );
        check(
            sign(&key, &case, Some(&mut rng)),
            sign_reference(&reference, &case, Some(&mut reference_rng)),
        );
    }
    if samples > 0 {
        time_suite(
            (name, "native", samples),
            24,
            generate,
            ml_dsa::SigningKey::verifying_key,
            AsRef::as_ref,
            |bytes| ml_dsa::VerifyingKey::try_from(bytes).unwrap(),
            (sign, verify),
        );
        time_suite(
            (name, "ml-dsa-0.1.3", samples),
            24,
            generate_reference,
            public_reference,
            |key| key.1.as_slice(),
            |bytes| {
                let encoded = ml_dsa_reference::EncodedVerifyingKey::<R>::try_from(bytes).unwrap();
                (ml_dsa_reference::VerifyingKey::decode(&encoded), encoded)
            },
            (sign_reference, verify_reference),
        );
    }
}

fn slh<P: slh_dsa::SlhDsaParams, R: slh_dsa_reference::ParameterSet>(
    name: &str,
    samples: usize,
    n: usize,
) {
    let generate = |_: &Input, rng: &mut ChaCha20Rng| slh_dsa::SigningKey::<P>::new(rng);
    let generate_reference =
        |_: &Input, rng: &mut ChaCha20Rng| slh_dsa_reference::SigningKey::<R>::new(rng);
    let public_reference = |key: &slh_dsa_reference::SigningKey<R>| {
        let key = key.as_ref().clone();
        let encoded = key.to_bytes();
        (key, encoded)
    };
    let sign = |key: &slh_dsa::SigningKey<P>, case: &Input, rng: Option<&mut ChaCha20Rng>| {
        match rng {
            Some(rng) => key.sign_randomized(&case.message, case.context, rng),
            None => key.sign_with_context(&case.message, case.context),
        }
        .unwrap()
    };
    let sign_reference =
        |key: &slh_dsa_reference::SigningKey<R>, case: &Input, rng: Option<&mut ChaCha20Rng>| {
            let mut entropy = [0; 32];
            let random = rng.map(|rng| {
                rng.fill_bytes(&mut entropy[..n]);
                &entropy[..n]
            });
            key.try_sign_with_context(&case.message, case.context, random)
                .unwrap()
                .to_bytes()
        };
    let verify = |key: &slh_dsa::VerifyingKey<P>, case: &Input, signature: &[u8]| {
        key.verify_with_context(&case.message, case.context, signature)
    };
    let verify_reference =
        |key: &(slh_dsa_reference::VerifyingKey<R>, _), case: &Input, signature: &[u8]| {
            let signature = slh_dsa_reference::Signature::<R>::try_from(signature).unwrap();
            key.0
                .try_verify_with_context(&case.message, case.context, &signature)
                .is_ok()
        };
    for case in inputs() {
        let key = generate(&case, &mut ChaCha20Rng::from_seed(case.seed));
        let reference = generate_reference(&case, &mut ChaCha20Rng::from_seed(case.seed));
        let public = key.verifying_key();
        let reference_public = public_reference(&reference);
        assert_eq!(key.to_bytes().as_slice(), reference.to_bytes().as_slice());
        assert_eq!(public.as_ref(), reference_public.1.as_slice());
        let mut rng = ChaCha20Rng::from_seed(case.entropy);
        let mut reference_rng = ChaCha20Rng::from_seed(case.entropy);
        let check = |sig, sig_reference| {
            validate(
                sig,
                sig_reference,
                |bytes| verify(&public, &case, bytes),
                |bytes| verify_reference(&reference_public, &case, bytes),
            );
        };
        check(
            sign(&key, &case, None),
            sign_reference(&reference, &case, None),
        );
        check(
            sign(&key, &case, Some(&mut rng)),
            sign_reference(&reference, &case, Some(&mut reference_rng)),
        );
    }
    if samples > 0 {
        time_suite(
            (name, "native", samples),
            1,
            generate,
            slh_dsa::SigningKey::verifying_key,
            AsRef::as_ref,
            |bytes| slh_dsa::VerifyingKey::try_from(bytes).unwrap(),
            (sign, verify),
        );
        time_suite(
            (name, "slh-dsa-0.2.0", samples),
            1,
            generate_reference,
            public_reference,
            |key| key.1.as_slice(),
            |bytes| {
                let key = slh_dsa_reference::VerifyingKey::<R>::try_from(bytes).unwrap();
                let encoded = key.to_bytes();
                (key, encoded)
            },
            (sign_reference, verify_reference),
        );
    }
}

fn describe(program: &str, args: &[&str]) -> String {
    Command::new(program)
        .args(args)
        .output()
        .ok()
        .filter(|result| result.status.success())
        .map_or_else(
            || "unknown".into(),
            |result| String::from_utf8_lossy(&result.stdout).trim().into(),
        )
}

fn main() {
    let mut samples = 9;
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--bench" => {}
            "--check" => samples = 0,
            "--quick" => samples = 3,
            _ => panic!("expected --check or --quick, got {arg}"),
        }
    }
    let revision = describe("git", &["rev-parse", "HEAD"]);
    let rust = describe("rustc", &["--version"]);
    let cpu = std::env::var("LEAN_DSA_BENCH_CPU")
        .or_else(|_| std::env::var("PROCESSOR_IDENTIFIER"))
        .unwrap_or_else(|_| std::env::consts::ARCH.into());
    eprintln!(
        "revision={revision} rust={rust} cpu={cpu} target={}-{} features=ml-dsa,slh-dsa,sphincs:{},asm-keccak:{},shared-shake:{} rustflags={:?}",
        std::env::consts::ARCH,
        std::env::consts::OS,
        cfg!(feature = "sphincs"),
        cfg!(feature = "asm-keccak"),
        cfg!(feature = "shared-shake"),
        std::env::var_os("RUSTFLAGS").unwrap_or_default()
    );
    if samples > 0 {
        println!(
            "scheme,implementation,operation,samples,batch,median_ns,min_ns,max_ns,allocations_case0,allocations_case1,allocations_case2"
        );
    }
    // Paired fixtures retain expanded keys and several large encoded signatures.
    // Keep that harness storage within a worker with an explicit stack size.
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            ml::<ml_dsa::MlDsa44, ml_dsa_reference::MlDsa44>("ML-DSA-44", samples);
            ml::<ml_dsa::MlDsa65, ml_dsa_reference::MlDsa65>("ML-DSA-65", samples);
            slh::<slh_dsa::Shake128s, slh_dsa_reference::Shake128s>(
                "SLH-DSA-SHAKE-128s",
                samples,
                16,
            );
            slh::<slh_dsa::Shake256s, slh_dsa_reference::Shake256s>(
                "SLH-DSA-SHAKE-256s",
                samples,
                32,
            );
            slh::<slh_dsa::Shake256f, slh_dsa_reference::Shake256f>(
                "SLH-DSA-SHAKE-256f",
                samples,
                32,
            );
        })
        .expect("start benchmark worker")
        .join()
        .expect("complete benchmark worker");
}
