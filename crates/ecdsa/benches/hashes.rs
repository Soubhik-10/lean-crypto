//! SHA-2 timing without curve operations. Compile the exact private backend source.

#[path = "../src/sha2.rs"]
mod native;

use sha2::Digest;
use std::{hint::black_box, time::Instant};

fn sample<D: Digest>(input: &[u8]) -> u128 {
    let start = Instant::now();
    for _ in 0..4096 {
        black_box(D::digest(black_box(input)));
    }
    start.elapsed().as_nanos() / 4096
}

fn compare<N: Digest, R: Digest>(name: &str) {
    let message = [0xa5; 4096];
    for length in [0, 32, 128, 4096] {
        let input = &message[..length];
        assert_eq!(N::digest(input).as_slice(), R::digest(input).as_slice());
        let mut native = [0; 7];
        let mut reference = [0; 7];
        for i in 0..7 {
            if i % 2 == 0 {
                native[i] = sample::<N>(input);
                reference[i] = sample::<R>(input);
            } else {
                reference[i] = sample::<R>(input);
                native[i] = sample::<N>(input);
            }
        }
        native.sort();
        reference.sort();
        for (backend, times) in [("native", native), ("sha2", reference)] {
            println!(
                "{name} {length} bytes {backend} median {} ns ({}..{})",
                times[3], times[0], times[6]
            );
        }
    }
    println!(
        "{name} native state {} bytes, sha2 state {} bytes",
        size_of::<N>(),
        size_of::<R>()
    );
}

fn main() {
    compare::<native::Sha384, sha2::Sha384>("SHA-384");
    compare::<native::Sha512, sha2::Sha512>("SHA-512");
}
