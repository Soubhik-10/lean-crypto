//! Native key import, signing and prepared verification timings.
use lean_ml_dsa::{MlDsa44, MlDsa65, MlDsaParams, SigningKey, VerifyingKey};
use std::{hint::black_box, time::Instant};

fn measure<T>(name: &str, count: usize, mut run: impl FnMut() -> T) {
    let mut samples = [0u128; 11];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..count {
            black_box(run());
        }
        *sample = start.elapsed().as_nanos() / count as u128;
    }
    samples.sort_unstable();
    println!("{name},{},{},{}", samples[5], samples[0], samples[10]);
}

fn parameters<P: MlDsaParams>(name: &str) {
    let key = SigningKey::<P>::from_seed(&[7; 32]);
    let public = key.verifying_key();
    let encoded = public.as_ref();
    let message = [0xa5; 32];
    let context = b"encoding";
    let signature = key.sign_with_context(&message, context).unwrap();
    measure(&format!("{name}/import"), 500, || {
        VerifyingKey::<P>::try_from(black_box(encoded)).unwrap()
    });
    measure(&format!("{name}/sign"), 100, || {
        key.sign_with_context(black_box(&message), context).unwrap()
    });
    measure(&format!("{name}/verify"), 1000, || {
        assert!(public.verify_with_context(black_box(&message), context, &signature));
    });
}

fn main() {
    parameters::<MlDsa44>("44");
    parameters::<MlDsa65>("65");
}
