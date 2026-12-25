//! Short and streaming SHAKE latency; run on an otherwise idle machine.
use lean_shake::{ExtendableOutput, Shake, Update, XofReader};
use std::{hint::black_box, time::Instant};

fn measure(name: &str, input_len: usize, output_len: usize, mut run: impl FnMut()) {
    let iterations = if input_len < 136 { 10_000 } else { 1_000 };
    let mut samples = [0; 7];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..iterations {
            run();
        }
        *sample = start.elapsed().as_nanos() / iterations;
    }
    samples.sort();
    println!(
        "{name},{input_len},{output_len},{},{},{}",
        samples[0], samples[3], samples[6]
    );
}

fn compare<const RATE: usize>()
where
    shake::Shake<RATE>: Default + ExtendableOutput + Update,
{
    let input = [0xab; 4096];
    for (input_len, output_len) in [(32, 64), (136, 272), (4096, 4096)] {
        let mut expected = [0; 4096];
        let mut reference = shake::Shake::<RATE>::default();
        reference.update(&input[..input_len]);
        reference.finalize_xof().read(&mut expected[..output_len]);
        let mut check = [0; 4096];
        let mut shared = Shake::<RATE>::default();
        shared.update(&input[..input_len]);
        shared.finalize_xof().read(&mut check[..output_len]);
        assert_eq!(check, expected);
        measure(&format!("shared-{RATE}"), input_len, output_len, || {
            let mut state = Shake::<RATE>::default();
            for chunk in black_box(&input[..input_len]).chunks(97) {
                state.update(chunk);
            }
            let mut reader = state.finalize_xof();
            let mut output = [0; 4096];
            for chunk in output[..output_len].chunks_mut(113) {
                reader.read(chunk);
            }
            black_box(output);
        });
        measure(&format!("reference-{RATE}"), input_len, output_len, || {
            let mut state = shake::Shake::<RATE>::default();
            for chunk in black_box(&input[..input_len]).chunks(97) {
                state.update(chunk);
            }
            let mut reader = state.finalize_xof();
            let mut output = [0; 4096];
            for chunk in output[..output_len].chunks_mut(113) {
                reader.read(chunk);
            }
            black_box(output);
        });
    }
}

fn main() {
    println!("implementation,input_bytes,output_bytes,min_ns,median_ns,max_ns");
    compare::<168>();
    compare::<136>();
    eprintln!(
        "absorber_bytes={} reader_bytes={}",
        core::mem::size_of::<Shake<136>>(),
        core::mem::size_of::<lean_shake::Shake256Reader>()
    );
}
