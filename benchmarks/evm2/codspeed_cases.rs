use super::{fixtures, native};
use divan::{Bencher, black_box};

#[divan::bench(args = [0, 1, 2])]
fn v160_facade_sign_cached(bencher: Bencher, index: usize) {
    use lean_crypto::{Signer, sphincs};
    let case = &fixtures().cases[index];
    let signer = sphincs::SigningKey::from_seed(&case.seed);
    assert_eq!(
        Signer::sign(&signer, &case.message).unwrap(),
        case.signature
    );
    bencher.bench(|| Signer::sign(black_box(&signer), black_box(&case.message)).unwrap());
}

#[divan::bench]
fn v160_facade_public_key_from_seed(bencher: Bencher) {
    let case = &fixtures().cases[0];
    assert_eq!(lean_crypto::sphincs::key_gen(&case.seed), case.public_key);
    bencher.bench(|| lean_crypto::sphincs::key_gen(black_box(&case.seed)));
}

#[divan::bench(args = [0, 1, 2])]
fn v160_facade_verify(bencher: Bencher, index: usize) {
    use lean_crypto::{Verifier, sphincs};
    let case = &fixtures().cases[index];
    let public = sphincs::VerifyingKey::from(case.public_key);
    assert!(public.verify(&case.message, case.signature.as_slice()));
    bencher.bench(|| {
        public.verify(
            black_box(&case.message),
            black_box(case.signature.as_slice()),
        )
    });
}

#[cfg(all(feature = "fast-keccak", target_arch = "x86_64"))]
#[divan::bench(consts = [62, 66, 82, 112, 120], args = ["portable", "dispatch"])]
fn v160_keccak_x4<const N: usize>(bencher: Bencher, backend: &str) {
    use lean_keccak::{keccak256_batch, keccak256_batch_portable};
    let inputs = core::array::from_fn(|lane| {
        core::array::from_fn::<_, N, _>(|i| (37 * i + 83 * lane + 11) as u8)
    });
    let expected = inputs.map(|input| alloy_primitives::keccak256_uncached(input).0);
    assert_eq!(keccak256_batch_portable(inputs), expected);
    assert_eq!(keccak256_batch(inputs), expected);
    match backend {
        "portable" => bencher.bench(|| keccak256_batch_portable(black_box(inputs))),
        "dispatch" => bencher.bench(|| keccak256_batch(black_box(inputs))),
        _ => unreachable!(),
    }
}

#[divan::bench(args = [0, 1, 2])]
fn v160_verify(bencher: Bencher, index: usize) {
    let case = &fixtures().cases[index];
    bencher.bench(|| {
        native::verify(
            black_box(&case.public_key),
            black_box(&case.message),
            black_box(case.signature.as_slice()),
        )
    });
}

#[divan::bench(args = [0, 1, 2])]
fn v160_sign(bencher: Bencher, index: usize) {
    let case = &fixtures().cases[index];
    bencher.bench(|| native::sign(black_box(&case.seed), black_box(&case.message)).unwrap());
}

#[divan::bench(args = [0, 1, 2])]
fn v160_sign_cached(bencher: Bencher, index: usize) {
    let case = &fixtures().cases[index];
    let signer = native::SigningKey::from_seed(&case.seed);
    assert_eq!(signer.sign(&case.message).unwrap(), case.signature);
    bencher.bench(|| signer.sign(black_box(&case.message)).unwrap());
}

#[divan::bench]
fn lean_sphincs_v160_public_key_from_seed(bencher: Bencher) {
    let case = &fixtures().cases[0];
    bencher.bench(|| native::key_gen(black_box(&case.seed)));
}

#[divan::bench]
fn v160_late_reject(bencher: Bencher) {
    let fixtures = fixtures();
    let case = &fixtures.cases[0];
    bencher.bench(|| {
        native::verify(
            black_box(&case.public_key),
            black_box(&case.message),
            black_box(fixtures.late_reject.as_slice()),
        )
    });
}

#[divan::bench]
fn ecrecover(bencher: Bencher) {
    let fixtures = fixtures();
    let provider = evm2::precompiles::crypto();
    bencher.bench(|| {
        provider.secp256k1_ecrecover(
            black_box(&fixtures.ec_signature),
            black_box(fixtures.ec_recovery_id),
            black_box(&fixtures.ec_message.0),
        )
    });
}

#[divan::bench(args = [64, 80, 1072])]
fn keccak256(bencher: Bencher, bytes: usize) {
    let input = [0x42; 1072];
    bencher.bench(|| alloy_primitives::keccak256(black_box(&input[..bytes])));
}

// The dependency uses its own hashing backend in both feature configurations.
#[divan::bench(args = [0, 1, 2])]
fn v160_reference_verify_wire(bencher: Bencher, index: usize) {
    let case = &fixtures().cases[index];
    bencher.bench(|| {
        super::reference::verify(
            black_box(&case.public_key),
            black_box(&case.message),
            black_box(case.signature.as_slice()),
        )
    });
}

// Parsed inputs expose the cost of verification without wire decoding.
#[divan::bench(args = [0, 1, 2])]
fn v160_reference_verify_parsed(bencher: Bencher, index: usize) {
    let case = &fixtures().cases[index];
    bencher.bench(|| {
        super::reference::verify_parsed(
            black_box(&case.reference_key),
            black_box(&case.message.0),
            black_box(&case.reference_signature),
        )
    });
}

#[divan::bench(args = [0, 1, 2])]
fn v160_reference_sign(bencher: Bencher, index: usize) {
    let case = &fixtures().cases[index];
    bencher.bench(|| super::reference::sign(black_box(&case.seed), black_box(&case.message)));
}

#[divan::bench]
fn lean_sphincs_v160_reference_public_key_from_seed(bencher: Bencher) {
    let case = &fixtures().cases[0];
    bencher.bench(|| super::reference::key_gen(black_box(&case.seed)));
}

#[divan::bench]
fn v160_reference_late_reject(bencher: Bencher) {
    let fixtures = fixtures();
    let case = &fixtures.cases[0];
    bencher.bench(|| {
        super::reference::verify(
            black_box(&case.public_key),
            black_box(&case.message),
            black_box(fixtures.late_reject.as_slice()),
        )
    });
}
