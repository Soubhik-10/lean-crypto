//! Matched scalar, four-message and split-stream workloads.
use super::Suite;
use alloy_primitives::keccak256_uncached;
use lean_shake::{ExtendableOutput, Update, XofReader};
use std::hint::black_box;

const INPUT: [u8; 4096] = {
    let mut bytes = [0; 4096];
    let mut i = 0;
    while i < bytes.len() {
        bytes[i] = (37 * i + 11) as u8;
        i += 1;
    }
    bytes
};

#[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
fn batch<const N: usize>(suite: &mut Suite) {
    let input: [[u8; N]; 4] = std::array::from_fn(|i| INPUT[i..i + N].try_into().unwrap());
    let expected = input.map(|msg| keccak256_uncached(msg).0);
    assert_eq!(lean_keccak::keccak256_batch(input), expected);
    let label = format!("Keccak-256-x4/{N}");
    suite.add(format!("{label}/native"), 4, move || {
        black_box(lean_keccak::keccak256_batch(black_box(input)));
    });
    suite.add(format!("{label}/Alloy"), 4, move || {
        black_box(black_box(input).map(|msg| keccak256_uncached(msg).0));
    });
}

fn stream<H: Default + Update + ExtendableOutput>(input: &[u8], output: &mut [u8], read: usize) {
    let mut h = H::default();
    for chunk in input.chunks(97) {
        h.update(chunk);
    }
    let mut reader = h.finalize_xof();
    for chunk in output.chunks_mut(read) {
        reader.read(chunk);
    }
}

fn shake<const RATE: usize>(suite: &mut Suite, name: &str)
where
    shake::Shake<RATE>: Default + Update + ExtendableOutput,
{
    for (n, out, read) in [
        (32, 64, 113),
        (RATE - 1, RATE + 1, 113),
        (RATE, 2 * RATE, 113),
        (RATE + 1, RATE - 1, 113),
        (74, 800, 20),
        (4096, 4096, 113),
    ] {
        let input = &INPUT[..n];
        let mut expected = vec![0; out];
        let mut hasher = shake::Shake::<RATE>::default();
        hasher.update(input);
        hasher.finalize_xof().read(&mut expected);
        let label = format!("{name}/{n}in-{out}out-{read}read");
        for (provider, call) in [
            (
                "native",
                stream::<lean_shake::Shake<RATE>> as fn(&[u8], &mut [u8], usize),
            ),
            ("RustCrypto", stream::<shake::Shake<RATE>>),
        ] {
            let mut output = vec![0; out];
            call(input, &mut output, read);
            assert_eq!(output, expected, "{label}/{provider}");
            suite.add(format!("{label}/{provider}"), 1, move || {
                call(black_box(input), &mut output, read);
                black_box(&output[..]);
            });
        }
    }
}

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "sse2",
    feature = "fast-keccak"
))]
#[path = "../../../crates/sphincs/src/hash/dispatch.rs"]
mod dispatch;

pub(super) fn sphincs_backend() -> &'static str {
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "sse2",
        feature = "fast-keccak"
    ))]
    if dispatch::uses_avx512(lean_sphincs::v160::PUBLIC_KEY_BYTES / 2) {
        return "AVX-512VL";
    }
    if cfg!(all(target_arch = "x86_64", target_feature = "avx2")) {
        "AVX2"
    } else if cfg!(all(target_arch = "x86_64", target_feature = "sse2")) {
        "SSE2"
    } else {
        "scalar"
    }
}

pub(super) fn batch_backend() -> &'static str {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        if lean_keccak::batch_uses_avx512() {
            "AVX-512VL"
        } else if cfg!(target_feature = "avx2") {
            "AVX2"
        } else {
            "SSE2"
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    "unavailable"
}

pub(super) fn register(suite: &mut Suite) {
    for n in [0, 32, 62, 66, 82, 112, 120, 135, 136, 137, 4096] {
        let input = &INPUT[..n];
        assert_eq!(lean_keccak::keccak256(input), keccak256_uncached(input).0);
        suite.add(format!("Keccak-256/{n}/native"), 1, move || {
            black_box(lean_keccak::keccak256(black_box(input)));
        });
        suite.add(format!("Keccak-256/{n}/Alloy"), 1, move || {
            black_box(keccak256_uncached(black_box(input)));
        });
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        eprintln!("Keccak-256 x4 dispatch: {}", batch_backend());
        batch::<62>(suite);
        batch::<66>(suite);
        batch::<82>(suite);
        batch::<112>(suite);
        batch::<120>(suite);
    }
    shake::<168>(suite, "SHAKE128");
    shake::<136>(suite, "SHAKE256");
    eprintln!("Keccak-256, SHAKE128 and SHAKE256 reference checks passed");
}
