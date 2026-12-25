//! Known answers, rate boundaries and independent SIMD states.

use alloy_primitives::keccak256_uncached;
use hex_literal::hex;

#[test]
fn matches_known_answers_and_alloy_across_rate_boundaries() {
    assert_eq!(
        lean_keccak::keccak256([]),
        hex!("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
    );
    assert_eq!(
        lean_keccak::keccak256(b"abc"),
        hex!("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
    );
    let input: [u8; 4096] = core::array::from_fn(|i| (i * 37 + 11) as u8);
    for length in 0..=input.len() {
        let bytes = &input[..length];
        let expected = keccak256_uncached(bytes).0;
        assert_eq!(lean_keccak::keccak256(bytes), expected, "length {length}");
        #[cfg(feature = "asm")]
        assert_eq!(
            lean_keccak::keccak256_asm(bytes),
            expected,
            "asm length {length}"
        );
    }
}

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
#[test]
fn simd_lanes_match_individual_hashes() {
    fn check<const N: usize>() {
        for pattern in 0u8..=u8::MAX {
            let inputs: [[u8; N]; lean_keccak::BATCH_WIDTH] = core::array::from_fn(|lane| {
                core::array::from_fn(|i| pattern.wrapping_add((i + lane * 83) as u8))
            });
            let expected = inputs.map(|input| keccak256_uncached(input).0);
            assert_eq!(lean_keccak::keccak256_batch(inputs), expected);
            assert_eq!(lean_keccak::keccak256_batch_portable(inputs), expected);
        }
    }
    check::<0>();
    check::<1>();
    check::<7>();
    check::<8>();
    check::<9>();
    check::<58>();
    check::<62>();
    check::<66>();
    check::<76>();
    check::<82>();
    check::<112>();
    check::<120>();
    check::<128>();
    check::<132>();
    check::<135>();
    println!(
        "Keccak portable lanes passed, AVX-512VL exercised = {}",
        lean_keccak::batch_uses_avx512()
    );
}
