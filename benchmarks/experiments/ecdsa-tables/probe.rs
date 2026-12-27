//! The fixture generator and timing path use the production and reference
//! libraries. The separately compiled stack driver reads identical fixtures.
use std::hint::black_box;

#[cfg(peaks)]
mod stack {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    static LOW: AtomicUsize = AtomicUsize::new(usize::MAX);

    // Same instrumented dependency / uninstrumented driver split as signing_stack.rs.
    #[unsafe(no_mangle)]
    #[inline(never)]
    pub extern "C" fn mcount() {
        let marker = 0u8;
        LOW.fetch_min((&raw const marker).addr(), Relaxed);
    }

    pub fn peak(f: impl FnOnce() -> bool) -> usize {
        LOW.store(usize::MAX, Relaxed);
        mcount();
        let start = LOW.load(Relaxed);
        assert!(f());
        start - LOW.load(Relaxed)
    }
}

#[cfg(not(peaks))]
fn batch<T>(count: usize, repeats: usize, mut f: impl FnMut() -> T) -> u128 {
    let start = std::time::Instant::now();
    for _ in 0..repeats {
        black_box(f());
    }
    start.elapsed().as_nanos() / (repeats * count) as u128
}

#[cfg(not(peaks))]
fn report(curve: &str, sec1: &str, n: usize, name: &str, samples: [u128; 7]) {
    print!("{curve},{sec1},{n},{name}");
    for ns in samples {
        print!(",{ns}");
    }
    println!();
}

#[cfg(not(peaks))]
fn phase<T>(curve: &str, name: &str, repeats: usize, mut f: impl FnMut() -> T) {
    black_box(f());
    report(
        curve,
        "phase",
        1,
        name,
        std::array::from_fn(|_| batch(1, repeats, &mut f)),
    );
}

macro_rules! run {
    ($curve:ident, $reference:ident, $hash:ty) => {{
        const NAME: &str = stringify!($curve);
        const FILE: &str = concat!(stringify!($curve), ".bin");

        #[cfg(not(peaks))]
        if std::env::args().nth(1).as_deref() == Some("validate") {
            use groups::$curve::{Prepared, ROUTES};
            use lean_crypto::ecdsa::$curve as native;
            use measured_ecdsa::$curve as trial;
            const W: usize = native::SECRET_KEY_BYTES;
            use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
            use signature::{Verifier, hazmat::PrehashVerifier};
            use $reference::ecdsa::{Signature as RefSig, VerifyingKey as RefKey};

            let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
            let mut scalar = [0; W];
            scalar[W - 1] = 7;
            let key = native::SigningKey::from_slice(&scalar).unwrap();
            let vk = key.verifying_key();
            let sigs: Vec<_> = (0..256u32)
                .map(|i| {
                    native::sign(&key, &i.to_be_bytes(), &mut rng)
                        .unwrap()
                        .to_bytes()
                })
                .collect();
            let order = trial::order();
            for compressed in [false, true] {
                let point = vk.to_sec1_point(compressed);
                let sec = point.as_bytes();
                let independent = RefKey::from_sec1_bytes(sec).unwrap();
                let check = |msg: &[u8], sig: &[u8], expected| {
                    assert_eq!(
                        RefSig::from_slice(sig).is_ok_and(|s| independent.verify(msg, &s).is_ok()),
                        expected
                    );
                    for (name, group) in ROUTES {
                        assert_eq!(group(&point, &[(msg, sig)]), expected, "{NAME} {name}");
                    }
                };
                for (i, sig) in sigs.iter().enumerate() {
                    check(&(i as u32).to_be_bytes(), sig, true);
                }
                let sig = sigs[0];
                let msg = 0u32.to_be_bytes();
                check(&[1], &sig, false);
                check(&msg, &sig[1..], false);
                check(&msg, &[sig.as_slice(), &[0]].concat(), false);
                for part in [0, W] {
                    for invalid in [[0; W], order] {
                        let mut malformed = sig;
                        malformed[part..part + W].copy_from_slice(&invalid);
                        check(&msg, &malformed, false);
                    }
                }
                let mut alternate = sig;
                let mut borrow = false;
                for i in (0..W).rev() {
                    (alternate[W + i], borrow) = order[i].borrowing_sub(sig[W + i], borrow);
                }
                assert!(!borrow);
                check(&msg, &alternate, true);

                // EncodedPoint has no unchecked constructor. Exercise malformed
                // SEC1 at all three import boundaries, before any reuse.
                let mut invalid = sec.to_vec();
                if compressed {
                    // Tag 05 is a separate compact form supported by the reference parser.
                    invalid[0] = 5;
                    assert!(native::VerifyingKey::from_sec1_bytes(&invalid).is_err());
                    assert!(trial::VerifyingKey::from_sec1_bytes(&invalid).is_err());
                }
                invalid[0] = 0xff;
                let mut outside = sec.to_vec();
                outside[1..].fill(0xff);
                for bad in [&[0][..], &sec[1..], &invalid, &outside] {
                    assert!(RefKey::from_sec1_bytes(bad).is_err());
                    assert!(native::VerifyingKey::from_sec1_bytes(bad).is_err());
                    assert!(trial::VerifyingKey::from_sec1_bytes(bad).is_err());
                    assert!(!native::verify(bad, &msg, &sig));
                }
            }

            // Q = G, e = 1, r = n-1, s = 1 makes the public sum infinity.
            scalar[W - 1] = 1;
            let unit = native::SigningKey::from_slice(&scalar).unwrap();
            let public = unit.verifying_key().to_sec1_point(false);
            let mut raw = [0; native::SIGNATURE_BYTES];
            raw[..W].copy_from_slice(&order);
            raw[W - 1] -= 1;
            raw[2 * W - 1] = 1;
            let mut digest = [0; native::DIGEST_BYTES];
            digest[native::DIGEST_BYTES - 1] = 1;
            assert!(!native::verify_prehash(public.as_bytes(), &digest, &raw));
            let reference = RefKey::from_sec1_bytes(public.as_bytes()).unwrap();
            assert!(
                reference
                    .verify_prehash(&digest, &RefSig::from_slice(&raw).unwrap())
                    .is_err()
            );
            let q = trial::VerifyingKey::from_sec1_bytes(public.as_bytes()).unwrap();
            assert!(!trial::Multiples::generator().verify(
                &trial::Multiples::of(&q),
                &digest,
                &trial::Signature::from_slice(&raw).unwrap()
            ));

            let public = vk.to_sec1_point(false);
            let mut bytes = public.as_bytes().to_vec();
            for signature in sigs {
                bytes.extend_from_slice(&signature);
            }
            std::fs::write(FILE, bytes).unwrap();
            println!(
                "{NAME} verified; encoded={} native={} adapter={} table={}",
                size_of::<native::EncodedPoint>(),
                size_of::<native::VerifyingKey>(),
                size_of::<Prepared>(),
                size_of::<trial::Multiples>()
            );
        } else {
            measure!($curve, $hash, NAME, FILE);
        }
        #[cfg(peaks)]
        measure!($curve, $hash, NAME, FILE);
    }};
}

macro_rules! measure {
    ($curve:ident, $hash:ty, $name:ident, $file:ident) => {{
        use groups::$curve::ROUTES;
        use lean_crypto::ecdsa::$curve as native;
        let data = std::fs::read($file).unwrap();
        let (wire, sigs) = data.split_at(native::PUBLIC_KEY_BYTES);
        let key = native::VerifyingKey::from_sec1_bytes(wire).unwrap();
        let messages: Vec<_> = (0..256u32).map(u32::to_be_bytes).collect();
        let all: Vec<_> = messages
            .iter()
            .map(|m| m.as_slice())
            .zip(sigs.chunks_exact(native::SIGNATURE_BYTES))
            .collect();
        assert_eq!(all.len(), 256);

        #[cfg(not(peaks))]
        {
            use measured_ecdsa::$curve as trial;
            use sha2::Digest;
            use signature::hazmat::PrehashVerifier;
            let k = trial::VerifyingKey::from_sec1_bytes(wire).unwrap();
            let g = trial::Multiples::generator();
            let q = trial::Multiples::of(&k);
            let (msg, raw) = all[0];
            let digest: [u8; native::DIGEST_BYTES] = <$hash>::digest(msg).into();
            let sig = native::Signature::from_slice(raw).unwrap();
            let parsed = trial::Signature::from_slice(raw).unwrap();
            phase($name, "hash", 4096, || <$hash>::digest(black_box(msg)));
            phase($name, "signature", 4096, || {
                native::Signature::from_slice(black_box(raw)).unwrap()
            });
            phase($name, "generator", 128, trial::Multiples::generator);
            phase($name, "public", 128, || trial::Multiples::of(black_box(&k)));
            phase($name, "math", 32, || {
                key.verify_prehash(black_box(&digest), &sig).unwrap()
            });
            phase($name, "math-g", 32, || {
                assert!(g.verify(&trial::Multiples::of(black_box(&k)), &digest, &parsed))
            });
            phase($name, "math-both", 32, || {
                assert!(g.verify(&q, black_box(&digest), &parsed))
            });
        }

        for (sec, compressed) in [("U", false), ("C", true)] {
            let point = key.to_sec1_point(compressed);
            #[cfg(not(peaks))]
            phase($name, sec, if compressed { 128 } else { 4096 }, || {
                native::VerifyingKey::from_sec1_bytes(black_box(point.as_bytes())).unwrap()
            });
            for count in [1usize, 8, 64, 256] {
                let cases = &all[..count];
                #[cfg(peaks)]
                for (name, group) in ROUTES {
                    let bytes = stack::peak(|| group(black_box(&point), black_box(cases)));
                    println!("{},{sec},{count},{name},{bytes}", $name);
                }
                #[cfg(not(peaks))]
                {
                    let mut samples = [[0u128; 7]; ROUTES.len()];
                    for (_, group) in ROUTES {
                        assert!(group(&point, &cases[..1]));
                    }
                    for round in 0..7 {
                        for step in 0..ROUTES.len() {
                            let i = (round + step) % ROUTES.len();
                            let (_, group) = ROUTES[i];
                            samples[i][round] = batch(count, 32usize.div_ceil(count), || {
                                assert!(group(black_box(&point), black_box(cases)))
                            });
                        }
                    }
                    for ((name, _), row) in ROUTES.into_iter().zip(samples) {
                        report($name, sec, count, name, row);
                    }
                }
            }
        }
    }};
}

fn main() {
    #[cfg(peaks)]
    println!("curve,sec1,messages,route,peak_bytes");
    #[cfg(not(peaks))]
    if std::env::args().nth(1).as_deref() == Some("measure") {
        println!("curve,sec1,messages,route,ns1,ns2,ns3,ns4,ns5,ns6,ns7");
    }
    run!(p384, p384, sha2::Sha384);
    run!(p521, p521, sha2::Sha512);
}
