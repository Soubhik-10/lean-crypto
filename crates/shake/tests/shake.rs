//! FIPS 202 examples and differential stream coverage.
//! Published examples: https://csrc.nist.gov/projects/cryptographic-standards-and-guidelines/example-values
use lean_shake::{ExtendableOutput, Shake, Shake128, Shake256, Update, XofReader};

#[test]
fn published_empty_examples() {
    let mut out = [0; 32];
    Shake128::default().finalize_xof().read(&mut out);
    assert_eq!(
        out,
        hex_literal::hex!("7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26")
    );
    Shake256::default().finalize_xof().read(&mut out);
    assert_eq!(
        out,
        hex_literal::hex!("46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f")
    );
    Shake128::default()
        .chain([0xa3; 200])
        .finalize_xof()
        .read(&mut out);
    assert_eq!(
        out,
        hex_literal::hex!("131ab8d2b594946b9c81333f9bb6e0ce75c3b93104fa3469d3917457385da037")
    );
    Shake256::default()
        .chain([0xa3; 200])
        .finalize_xof()
        .read(&mut out);
    assert_eq!(
        out,
        hex_literal::hex!("cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d")
    );
}

fn streams<const RATE: usize>()
where
    shake::Shake<RATE>: Default + ExtendableOutput + Update,
{
    let input: [u8; 505] = core::array::from_fn(|i| i as u8);
    for len in [0, 1, 7, 8, RATE - 1, RATE, RATE + 1, 2 * RATE, input.len()] {
        let mut reference = shake::Shake::<RATE>::default();
        reference.update(&input[..len]);
        let mut expected = [0; 701];
        reference.finalize_xof().read(&mut expected);
        for split in [0, len / 2, len] {
            let mut state = Shake::<RATE>::default();
            state.update(&input[..split]);
            state.update(&[]);
            let mut clone = state.clone();
            state.update(&input[split..len]);
            clone.update(&input[split..len]);
            let mut reader = state.finalize_xof();
            reader.read(&mut []);
            let mut actual = [0; 701];
            reader.read(&mut actual[..RATE - 1]);
            reader.read(&mut []);
            let mut fork = reader.clone();
            reader.read(&mut actual[RATE - 1..RATE + 1]);
            reader.read(&mut actual[RATE + 1..]);
            assert_eq!(actual, expected);
            let mut tail = [0; 701];
            fork.read(&mut tail[..702 - RATE]);
            assert_eq!(&tail[..702 - RATE], &expected[RATE - 1..]);
            clone.finalize_xof().read(&mut actual);
            assert_eq!(actual, expected);
        }
        // RustCrypto sha3 is a second API/implementation of FIPS 202 SHAKE.
        let mut independent = [0; 701];
        if RATE == 168 {
            sha3::Shake128::default()
                .chain(&input[..len])
                .finalize_xof()
                .read(&mut independent);
        } else {
            sha3::Shake256::default()
                .chain(&input[..len])
                .finalize_xof()
                .read(&mut independent);
        }
        assert_eq!(independent, expected);
    }
}

#[test]
fn incremental_streams() {
    streams::<168>();
    streams::<136>();
}
