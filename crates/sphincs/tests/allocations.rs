//! Allocation counting for the public signature operations.

mod common;

use lean_sphincs::{B256, SigningKey, key_gen, sign, verify};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    cell::Cell,
};

struct CountingAllocator;

// The measured calls are synchronous. Ignore allocations on test harness threads.
thread_local! {
    static ALLOCATIONS: Cell<Option<usize>> = const { Cell::new(None) };
}

fn record_allocation() {
    let _ = ALLOCATIONS.try_with(|count| {
        if let Some(n) = count.get() {
            count.set(Some(n + 1));
        }
    });
}

// SAFETY: All operations delegate to System with exactly the caller's arguments.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        record_allocation();
        // SAFETY: The allocator contract is forwarded to System.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        // SAFETY: The allocator contract is forwarded to System.
        unsafe { System.dealloc(pointer, layout) }
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        record_allocation();
        // SAFETY: The allocator contract is forwarded to System.
        unsafe { System.realloc(pointer, layout, size) }
    }
}

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

#[test]
fn signature_operations_allocate_nothing() {
    let (public_key, message, signature) = common::known_answer();
    assert!(verify(&public_key, &message, &signature));
    let seed: B256 = "0x0b30557a9fc4e90e33587da2c7ec11365b80a5caef14395e83a8cdf2173c6186"
        .parse()
        .unwrap();
    ALLOCATIONS.set(Some(0));
    let valid = verify(&public_key, &message, &signature);
    let generated_key = key_gen(&seed);
    let generated_signature = sign(&seed, &message);
    let signer = SigningKey::from_seed(&seed);
    let cached_key = signer.public_key();
    let cached_signature = signer.sign(&message);
    assert_eq!(ALLOCATIONS.take(), Some(0));
    assert!(valid);
    assert_eq!(generated_key, public_key);
    assert_eq!(generated_signature.unwrap().as_slice(), signature);
    assert_eq!(cached_key, public_key);
    assert_eq!(cached_signature.unwrap().as_slice(), signature);
}
