//! Runtime agreement and opt-in timing for the top XMSS cache.

use core::{convert::Infallible, hint::black_box, mem::size_of};
use std::time::{Duration, Instant};

use lean_slh_dsa::{
    PreparedSigningKey, Shake128s, Shake256f, Shake256s, SigningKey, SlhDsaParams,
    rand_core::{TryCryptoRng, TryRng},
};
use zeroize::Zeroizing;

// Fixed entropy for reproducible key generation and randomized signatures.
struct FixedEntropy(u8);

impl TryRng for FixedEntropy {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Self::Error> {
        let mut bytes = [0; 4];
        self.try_fill_bytes(&mut bytes)?;
        Ok(u32::from_le_bytes(bytes))
    }

    fn try_next_u64(&mut self) -> Result<u64, Self::Error> {
        let mut bytes = [0; 8];
        self.try_fill_bytes(&mut bytes)?;
        Ok(u64::from_le_bytes(bytes))
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Self::Error> {
        for byte in dst {
            *byte = self.0;
            self.0 = self.0.wrapping_add(1);
        }
        Ok(())
    }
}

impl TryCryptoRng for FixedEntropy {}

fn compare<P: SlhDsaParams>(node_bytes: usize) {
    assert_eq!(SigningKey::<P>::TOP_TREE_CACHE_LEN, node_bytes);
    let generated = SigningKey::<P>::new(&mut FixedEntropy(7));
    let bytes = Zeroizing::new(generated.to_bytes());
    let imported = SigningKey::<P>::from_bytes_checked(bytes.as_slice()).unwrap();
    assert!(Zeroizing::new(imported.to_bytes()) == bytes);
    let mut storage = vec![0; node_bytes];

    assert!(generated.prepare(&mut storage[..node_bytes - 1]).is_err());
    for key in [&generated, &imported] {
        let prepared = key.prepare(&mut storage).unwrap();
        assert!(format!("{prepared:?}") == "PreparedSigningKey { .. }");
        for (message, context) in [
            (&b"first"[..], &[][..]),
            (&b"second message"[..], &[0x95; 255][..]),
        ] {
            let deterministic = key.sign_with_context(message, context).unwrap();
            let cached = prepared.sign_with_context(message, context).unwrap();
            assert_eq!(cached.as_ref(), deterministic.as_ref());
            let mut output = vec![0; cached.as_ref().len()];
            prepared
                .sign_with_context_into(message, context, &mut output)
                .unwrap();
            assert_eq!(output, deterministic.as_ref());
            assert!(
                key.verifying_key()
                    .verify_with_context(message, context, cached.as_ref())
            );

            let randomized = key
                .sign_randomized(message, context, &mut FixedEntropy(19))
                .unwrap();
            let cached = prepared
                .sign_randomized(message, context, &mut FixedEntropy(19))
                .unwrap();
            assert_eq!(cached.as_ref(), randomized.as_ref());
            prepared
                .sign_randomized_into(message, context, &mut FixedEntropy(19), &mut output)
                .unwrap();
            assert_eq!(output, randomized.as_ref());
            let mut rng = FixedEntropy(19);
            assert!(
                prepared
                    .sign_randomized_into(message, &[0; 256], &mut rng, &mut output)
                    .is_err()
            );
            assert_eq!(rng.0, 19);
            assert_eq!(output, randomized.as_ref());
            assert!(
                key.verifying_key()
                    .verify_with_context(message, context, cached.as_ref())
            );
        }
        let mut rng = FixedEntropy(19);
        assert!(
            prepared
                .sign_randomized(b"message", &[0; 256], &mut rng)
                .is_err()
        );
        assert_eq!(rng.0, 19);
    }
}

#[test]
fn cached_128s_matches() {
    compare::<Shake128s>(16_352);
}

#[test]
fn cached_256s_matches() {
    compare::<Shake256s>(16_320);
}

#[test]
fn cached_256f_matches() {
    compare::<Shake256f>(960);
}

#[test]
fn checked_import_and_prepare_reject_mismatched_roots() {
    let key = SigningKey::<Shake256f>::new(&mut FixedEntropy(1));
    let mut encoded = Zeroizing::new(key.to_bytes());
    assert!(SigningKey::<Shake256f>::from_bytes_checked(&encoded[..127]).is_err());
    assert!(SigningKey::<Shake256s>::from_bytes_checked(encoded.as_slice()).is_err());
    encoded[127] ^= 1;
    assert!(SigningKey::<Shake256f>::from_bytes_checked(encoded.as_slice()).is_err());
    let invalid = SigningKey::<Shake256f>::try_from(encoded.as_slice()).unwrap();
    let mut storage = [0; SigningKey::<Shake256f>::TOP_TREE_CACHE_LEN];
    assert!(invalid.prepare(&mut storage).is_err());
}

fn time(operation: impl FnOnce()) -> Duration {
    let start = Instant::now();
    operation();
    start.elapsed()
}

fn measure<P: SlhDsaParams>(name: &str) {
    const SAMPLES: u8 = 11;
    let cache_bytes = SigningKey::<P>::TOP_TREE_CACHE_LEN;
    let key = SigningKey::<P>::new(&mut FixedEntropy(7));
    let mut storage = vec![0; cache_bytes];
    let mut setup_storage = vec![0; cache_bytes];
    let prepared = key.prepare(&mut storage).unwrap();
    let public_root_cost = || {
        black_box(SigningKey::<P>::new(&mut FixedEntropy(black_box(7))));
    };
    let uncached = |msg: &[u8]| {
        black_box(key.sign_with_context(black_box(msg), b"bench").unwrap());
    };
    let cached = |msg: &[u8]| {
        black_box(
            prepared
                .sign_with_context(black_box(msg), b"bench")
                .unwrap(),
        );
    };
    let expected = key.sign_with_context(b"warmup", b"bench").unwrap();
    let actual = prepared.sign_with_context(b"warmup", b"bench").unwrap();
    assert_eq!(expected.as_ref(), actual.as_ref());
    assert!(
        key.verifying_key()
            .verify_with_context(b"warmup", b"bench", actual.as_ref())
    );
    let mut samples = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for i in 0..SAMPLES {
        samples[0].push(time(public_root_cost));
        samples[1].push(time(|| {
            black_box(key.prepare(black_box(&mut setup_storage)).unwrap());
        }));
        let message = [i; 64];
        if i % 2 == 0 {
            samples[2].push(time(|| uncached(&message)));
            samples[3].push(time(|| cached(&message)));
        } else {
            samples[3].push(time(|| cached(&message)));
            samples[2].push(time(|| uncached(&message)));
        }
    }
    // Preserve the matching by message before sorting the individual timings.
    let mut savings: [_; SAMPLES as usize] = std::array::from_fn(|i| {
        samples[2][i].as_nanos() as i128 - samples[3][i].as_nanos() as i128
    });
    savings.sort_unstable();
    let saved = savings[savings.len() / 2];
    let stats = samples.each_mut().map(|elapsed| {
        elapsed.sort_unstable();
        let ms = |duration: Duration| duration.as_secs_f64() * 1e3;
        format!(
            "{:.3} [{:.3}..{:.3}]",
            ms(elapsed[5]),
            ms(elapsed[0]),
            ms(elapsed[10])
        )
    });
    println!(
        "{name}: retained {cache_bytes}+{} bytes | keygen {} | prepare {} | uncached {} | cached {}",
        size_of::<PreparedSigningKey<'_, P>>(),
        stats[0],
        stats[1],
        stats[2],
        stats[3],
    );
    if saved > 0 {
        let setup = samples[1][samples[1].len() / 2].as_nanos();
        let count = setup.div_ceil(saved as u128);
        println!(
            "{name} median paired saving {saved} ns, estimated break-even (signatures) {count}"
        );
    } else {
        println!("{name} median paired saving {saved} ns, no observed break-even");
    }
}

#[test]
#[ignore = "release benchmark; run explicitly on an idle machine"]
fn measure_top_tree_cache() {
    println!("median [min..max] over 11 observations in milliseconds");
    measure::<Shake128s>("128s");
    measure::<Shake256s>("256s");
    measure::<Shake256f>("256f");
}
