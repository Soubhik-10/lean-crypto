//! Standalone call sites for assembly, timing and instrumented stack measurements.
//! Build instructions and public fixtures are in SIGNING_STACK.md.

#![cfg_attr(not(any(signing_timings, signing_peaks)), no_std)]

#[cfg(all(signing_timings, signing_peaks))]
compile_error!("build separate timing and instrumented probes");

use lean_crypto::{Signer, ml_dsa, slh_dsa};
use ml_dsa::{MlDsa44, MlDsa65, SigningKey as MlKey};
use slh_dsa::{PreparedSigningKey, Shake128s, Shake256f, Shake256s, SigningKey as SlhKey};

macro_rules! probe {
    ($key:ty, $direct:ident, $into:ident $(, $facade:ident)?) => {
        #[unsafe(no_mangle)]
        #[inline(never)]
        pub fn $direct(key: &$key, message: &[u8], output: &mut [u8]) -> bool {
            let Ok(signature) = key.sign_with_context(message, &[]) else {
                return false;
            };
            output.copy_from_slice(signature.as_ref());
            true
        }

        $(
            #[unsafe(no_mangle)]
            #[inline(never)]
            pub fn $facade(key: &$key, message: &[u8], output: &mut [u8]) -> bool {
                let Ok(signature) = Signer::sign(key, message) else {
                    return false;
                };
                output.copy_from_slice(signature.as_ref());
                true
            }
        )?

        #[unsafe(no_mangle)]
        #[inline(never)]
        pub fn $into(key: &$key, message: &[u8], output: &mut [u8]) -> bool {
            key.sign_with_context_into(message, &[], output).is_ok()
        }
    };
}

probe!(MlKey<MlDsa44>, ml44_direct, ml44_into, ml44_facade);
probe!(MlKey<MlDsa65>, ml65_direct, ml65_into, ml65_facade);
probe!(
    SlhKey<Shake128s>,
    slh128s_direct,
    slh128s_into,
    slh128s_facade
);
probe!(
    SlhKey<Shake256s>,
    slh256s_direct,
    slh256s_into,
    slh256s_facade
);
probe!(
    SlhKey<Shake256f>,
    slh256f_direct,
    slh256f_into,
    slh256f_facade
);
probe!(
    PreparedSigningKey<'_, Shake128s>,
    slh128s_cached,
    slh128s_cached_into
);
probe!(
    PreparedSigningKey<'_, Shake256s>,
    slh256s_cached,
    slh256s_cached_into
);
probe!(
    PreparedSigningKey<'_, Shake256f>,
    slh256f_cached,
    slh256f_cached_into
);

#[cfg(signing_peaks)]
mod stack {
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    static LOW: AtomicUsize = AtomicUsize::new(usize::MAX);

    // The single-threaded driver is compiled without -Zinstrument-mcount.
    // Instrumented dependencies call this after allocating each function frame.
    #[unsafe(no_mangle)]
    #[inline(never)]
    pub extern "C" fn mcount() {
        let marker = 0u8;
        LOW.fetch_min((&raw const marker).addr(), Relaxed);
    }

    pub fn peak(sign: impl FnOnce() -> bool) -> usize {
        LOW.store(usize::MAX, Relaxed);
        mcount();
        let start = LOW.load(Relaxed);
        assert!(sign());
        let bytes = start.saturating_sub(LOW.load(Relaxed));
        assert!(bytes > 0, "build dependencies with -Zinstrument-mcount");
        bytes
    }
}

#[cfg(any(signing_timings, signing_peaks))]
fn main() {
    use std::hint::black_box;

    type Sign<K> = fn(&K, &[u8], &mut [u8]) -> bool;
    const PLAIN: [&str; 3] = ["direct", "trait", "buffer"];

    fn measure<K, const N: usize>(
        name: &str,
        key: &K,
        message: &[u8],
        expected: &[u8],
        methods: [Sign<K>; N],
        labels: [&str; N],
        _batch: u128,
    ) {
        let mut output = vec![0; expected.len()];
        for (mode, sign) in labels.into_iter().zip(methods) {
            output.fill(0x5a);
            #[cfg(signing_peaks)]
            {
                let bytes = stack::peak(|| sign(key, black_box(message), black_box(&mut output)));
                println!("{name} {mode} {bytes} bytes");
            }
            #[cfg(signing_timings)]
            assert!(sign(key, message, &mut output), "{name} {mode}");
            assert!(output == expected, "{name} {mode} signature mismatch");
        }

        #[cfg(signing_timings)]
        {
            let mut samples = [[0u128; 7]; N];
            for sample in 0..7 {
                for offset in 0..N {
                    let i = (sample + offset) % N;
                    let start = std::time::Instant::now();
                    for _ in 0.._batch {
                        assert!(methods[i](key, black_box(message), black_box(&mut output)));
                        black_box(&output);
                    }
                    samples[i][sample] = start.elapsed().as_nanos() / _batch;
                }
            }
            for (mode, times) in labels.into_iter().zip(&mut samples) {
                times.sort_unstable();
                println!("{name} {mode} {} ns [{}, {}]", times[3], times[0], times[6]);
            }
        }
    }

    fn ml<P: ml_dsa::MlDsaParams>(name: &str, methods: [Sign<MlKey<P>>; 3]) {
        let key = MlKey::<P>::from_seed(&[7; 32]);
        // Public messages selected for distinct deterministic retry counts.
        for byte in [1, 9, 17] {
            let message = [byte; 32];
            let expected = key.sign_with_context(&message, &[]).unwrap();
            assert!(
                key.verifying_key_ref()
                    .verify_with_context(&message, &[], &expected)
            );
            measure(
                &format!("{name}/{byte}"),
                &key,
                &message,
                &expected,
                methods,
                PLAIN,
                32,
            );
        }
    }
    ml("ML-DSA-44", [ml44_direct, ml44_facade, ml44_into]);
    ml("ML-DSA-65", [ml65_direct, ml65_facade, ml65_into]);

    fn slh<P: slh_dsa::SlhDsaParams>(
        name: &str,
        encoded: &[u8],
        methods: [Sign<SlhKey<P>>; 3],
        cached: [fn(&PreparedSigningKey<'_, P>, &[u8], &mut [u8]) -> bool; 2],
    ) {
        let key = SlhKey::<P>::try_from(encoded).unwrap();
        let mut nodes = vec![0; SlhKey::<P>::TOP_TREE_CACHE_LEN];
        let prepared = key.prepare(&mut nodes).unwrap();
        let message = [0x11; 32];
        let expected = key.sign_with_context(&message, &[]).unwrap();
        let expected = expected.as_ref();
        assert!(
            key.verifying_key()
                .verify_with_context(&message, &[], expected)
        );
        measure(name, &key, &message, expected, methods, PLAIN, 1);
        let [owned, into] = cached;
        measure(
            name,
            &prepared,
            &message,
            expected,
            [owned as Sign<_>, into as Sign<_>],
            ["cached", "cached-buffer"],
            1,
        );
    }
    slh(
        "SHAKE-128s",
        &include_bytes!("../../../crates/crypto/tests/vectors/shake128s.bin")[..64],
        [slh128s_direct, slh128s_facade, slh128s_into],
        [slh128s_cached, slh128s_cached_into],
    );
    slh(
        "SHAKE-256s",
        &include_bytes!("../../../crates/crypto/tests/vectors/shake256s.bin")[..128],
        [slh256s_direct, slh256s_facade, slh256s_into],
        [slh256s_cached, slh256s_cached_into],
    );
    slh(
        "SHAKE-256f",
        &include_bytes!("../../../crates/crypto/tests/vectors/shake256f.bin")[..128],
        [slh256f_direct, slh256f_facade, slh256f_into],
        [slh256f_cached, slh256f_cached_into],
    );
}
