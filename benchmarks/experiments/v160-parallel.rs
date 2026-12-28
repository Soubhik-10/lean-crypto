//! Windows 160-v1 isolated cache and FORS experiments. See v160-parallel.md.

use candidate::{B256, Message, SignError, Signature, SigningKey, ThreadPool, ThreadPoolBuilder};
use std::hint::black_box;
#[cfg(not(peaks))]
use std::time::Instant;

// Driver and callback are deliberately built without mcount instrumentation.
#[cfg(peaks)]
mod meter {
    use std::{
        alloc::{GlobalAlloc, Layout, System},
        cell::Cell,
        sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
    };

    include!(env!("COUNTING_ALLOCATOR"));
    thread_local! { static SLOT: Cell<usize> = const { Cell::new(0) }; }
    // Slot 0 is the caller. Pool N uses slots N..2*N.
    static LOW: [AtomicUsize; 8] = [const { AtomicUsize::new(usize::MAX) }; 8];
    static BASE: [AtomicUsize; 8] = [const { AtomicUsize::new(0) }; 8];

    #[unsafe(no_mangle)]
    #[inline(never)]
    pub extern "C" fn mcount() {
        let marker = 0u8;
        let address = (&raw const marker).addr();
        let low = &LOW[SLOT.get()];
        if address < low.load(Relaxed) {
            low.store(address, Relaxed);
        }
    }

    #[inline(always)]
    pub fn anchor(i: usize) {
        SLOT.set(i);
        LOW[i].store(usize::MAX, Relaxed);
        mcount();
        BASE[i].store(LOW[i].load(Relaxed), Relaxed);
    }

    #[inline(always)]
    pub fn begin(n: usize) {
        for i in n..2 * n {
            LOW[i].store(BASE[i].load(Relaxed), Relaxed);
        }
        anchor(0);
        ALLOCATIONS.store(0, Relaxed);
        COUNTING.store(true, Relaxed);
    }

    pub fn end(n: usize) -> ([usize; 5], usize) {
        COUNTING.store(false, Relaxed);
        let mut depths = [0; 5];
        for (slot, i) in std::iter::once(0).chain(n..2 * n).enumerate() {
            depths[slot] = BASE[i].load(Relaxed).saturating_sub(LOW[i].load(Relaxed));
        }
        assert!(depths[0] > 0);
        (depths, ALLOCATIONS.load(Relaxed))
    }
}

fn pool(n: usize) -> ThreadPool {
    let builder = ThreadPoolBuilder::new().num_threads(n);
    #[cfg(peaks)]
    let builder = builder.spawn_handler(move |worker| {
        std::thread::Builder::new().spawn(move || {
            meter::anchor(n + worker.index());
            worker.run();
        })?;
        Ok(())
    });
    let pool = builder.build().unwrap();
    pool.broadcast(|_| ());
    pool
}

fn measure<T>(sample: usize, n: usize, op: &str, index: usize, call: impl FnOnce() -> T) -> T {
    #[cfg(peaks)]
    meter::begin(n);
    #[cfg(not(peaks))]
    let start = Instant::now();
    let result = black_box(call());
    #[cfg(not(peaks))]
    {
        let ns = start.elapsed().as_nanos();
        println!("{sample},{n},{op},{index},{ns}");
    }
    #[cfg(peaks)]
    {
        let (depths, alloc) = meter::end(n);
        let total: usize = depths.iter().sum();
        let [caller, a, b, c, d] = depths;
        println!("{sample},{n},{op},{index},{caller},{a},{b},{c},{d},{total},{alloc}");
    }
    result
}

fn validate(pools: &[ThreadPool]) {
    let seed = B256::new(core::array::from_fn(|i| (37 * i + 11) as u8));
    let (pk, message, bytes) = common::known_answer();
    let serial = SigningKey::from_seed(&seed);
    let original = lean_sphincs::SigningKey::from_seed(&seed);
    assert_eq!(original.public_key(), pk);
    let signature = original.sign(&message).unwrap();
    assert_eq!(signature.as_slice(), bytes);
    assert_eq!(serial.sign(&message), Ok(signature));
    for p in pools {
        let ready = SigningKey::from_pool(&seed, p);
        ready.check_paths(&serial);
        assert_eq!(ready.public_key(), pk);
        assert_eq!(original.sign_parallel(&message, p).unwrap(), signature);
        for groups in [false, true] {
            let actual = ready.experiment(&message, Some(p), groups, 0).unwrap();
            assert_eq!(actual, signature);
            assert!(candidate::verify(&pk, &message, actual.as_slice()));
            let mut changed = actual;
            changed[20] ^= 1;
            assert!(!candidate::verify(&pk, &message, changed.as_slice()));
            assert!(!lean_sphincs::verify(&pk, &message, changed.as_slice()));
            for (mask, error) in [
                (15, SignError::RandomizerExhausted),
                (7, SignError::CounterExhausted { layer: 0 }),
                (6, SignError::CounterExhausted { layer: 1 }),
                (4, SignError::CounterExhausted { layer: 2 }),
            ] {
                let expected = serial.experiment(&message, None, false, mask);
                assert_eq!(expected, Err(error));
                assert_eq!(ready.experiment(&message, Some(p), groups, mask), expected);
            }
        }
    }
}

#[path = "../../crates/sphincs/tests/common/mod.rs"]
mod common;

fn main() {
    eprintln!(
        "tree,key,address,reader,lanes,roots = {:?}",
        candidate::LAYOUT
    );
    assert_eq!(candidate::LAYOUT[4], 2);
    assert_eq!(candidate::SIGNATURE_LIMIT, 130_687);
    if std::env::args().nth(1).as_deref() == Some("validate") {
        validate(&[pool(1), pool(2), pool(4)]);
        return;
    }
    #[cfg(peaks)]
    println!("fixture,workers,operation,index,caller,w1,w2,w3,w4,sum_bytes,allocations");
    #[cfg(not(peaks))]
    {
        println!("fixture,workers,operation,index,ns");
        for i in 0..7 {
            for j in 0..3 {
                let n = [1, 2, 4][(i + j) % 3];
                drop(measure(i, n, "pool_ready", 0, || pool(n)));
            }
        }
    }
    let pools = [pool(1), pool(2), pool(4)];
    for i in 0..if cfg!(peaks) { 1 } else { 7 } {
        let seed = B256::repeat_byte(0x42 + i as u8);
        let messages: [Message; 4] =
            core::array::from_fn(|j| Message::repeat_byte(0x23 + i as u8 + j as u8));
        let oracle = lean_sphincs::SigningKey::from_seed(&seed);
        let pk = oracle.public_key();
        let expected: [Signature; 4] = messages.map(|m| oracle.sign(&m).unwrap());
        for (m, sig) in messages.iter().zip(&expected) {
            assert!(lean_sphincs::verify(&pk, m, sig.as_slice()));
            assert!(candidate::verify(&pk, m, sig.as_slice()));
        }
        let control = SigningKey::from_seed(&seed);
        assert_eq!(control.public_key(), pk);
        assert_eq!(
            measure(i, 0, "keygen", 0, || lean_sphincs::key_gen(black_box(
                &seed
            ))),
            pk
        );
        let one = measure(i, 0, "one_shot", 0, || {
            lean_sphincs::sign(black_box(&seed), &messages[0])
        });
        assert_eq!(one.unwrap(), expected[0]);
        for offset in 0..4 {
            let mode = (i + offset) % 4;
            if mode == 0 {
                let key = measure(i, 0, "cache", 0, || {
                    lean_sphincs::SigningKey::from_seed(black_box(&seed))
                });
                assert_eq!(key.public_key(), pk);
                for (j, m) in messages.iter().enumerate() {
                    let result = measure(i, 0, "serial", j, || key.sign(black_box(m)));
                    assert_eq!(result.unwrap(), expected[j]);
                }
                continue;
            }
            let p = &pools[mode - 1];
            let n = p.current_num_threads();
            let key = measure(i, n, "cache", 0, || {
                SigningKey::from_pool(black_box(&seed), p)
            });
            key.check_paths(&control);
            for groups in [i % 2 == 0, i % 2 != 0] {
                let name = if groups { "xmss_fors" } else { "xmss" };
                for (j, m) in messages.iter().enumerate() {
                    let result = measure(i, n, name, j, || {
                        key.experiment(black_box(m), Some(p), black_box(groups), 0)
                    });
                    assert_eq!(result.unwrap(), expected[j]);
                }
            }
        }
    }
}
