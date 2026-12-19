//! Allocation counts for the enabled ECDSA curves.

#![cfg(any(feature = "p384", feature = "p521"))]

use rand_chacha::{ChaCha20Rng, rand_core::SeedableRng};
use sha2::Digest;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

struct CountingAllocator;

static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);

// SAFETY: Each operation forwards its arguments unchanged to System.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: The allocator contract is forwarded to System.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: The allocator contract is forwarded to System.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCATIONS.fetch_add(1, Ordering::Relaxed);
        }
        // SAFETY: The allocator contract is forwarded to System.
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

#[test]
fn signature_operations_allocate_nothing() {
    let mut rng = ChaCha20Rng::from_seed([0x42; 32]);
    let message = b"ECDSA allocation test";

    macro_rules! check_curve {
        ($curve:ident, $hash:ty) => {{
            use lean_ecdsa::$curve as curve;
            let digest: [u8; curve::DIGEST_BYTES] = <$hash>::digest(message).into();
            let key = curve::key_gen(&mut rng);
            let public_key = curve::VerifyingKey::from(&key).to_encoded_point(false);
            let signature = curve::sign(&key, message, &mut rng).unwrap();
            assert!(curve::verify(
                public_key.as_bytes(),
                message,
                &signature.to_bytes()
            ));
            let signature = curve::sign_prehash(&key, &digest, &mut rng).unwrap();
            assert!(curve::verify_prehash(
                public_key.as_bytes(),
                &digest,
                &signature.to_bytes()
            ));
        }};
    }

    COUNTING.store(true, Ordering::SeqCst);
    #[cfg(feature = "p384")]
    check_curve!(p384, sha2::Sha384);
    #[cfg(feature = "p521")]
    check_curve!(p521, sha2::Sha512);
    COUNTING.store(false, Ordering::SeqCst);

    assert_eq!(ALLOCATIONS.load(Ordering::SeqCst), 0);
}
