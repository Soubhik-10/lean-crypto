//! SHAKE split-stream latency. Run on an otherwise idle machine.
use lean_shake::{ExtendableOutput, Shake, Update, XofReader};
use std::{hint::black_box, time::Instant};

fn stream<H: Default + ExtendableOutput + Update>(
    input: &[u8],
    output: &mut [u8],
    read_chunk: usize,
) {
    let mut state = H::default();
    for chunk in input.chunks(97) {
        state.update(chunk);
    }
    let mut reader = state.finalize_xof();
    for chunk in output.chunks_mut(read_chunk) {
        reader.read(chunk);
    }
}

fn sample<H: Default + ExtendableOutput + Update>(
    input: &[u8],
    output: &mut [u8],
    read_chunk: usize,
) -> u128 {
    let iterations = if input.len() < 136 { 10_000 } else { 1_000 };
    let start = Instant::now();
    for _ in 0..iterations {
        stream::<H>(black_box(input), output, read_chunk);
        black_box(&*output);
    }
    start.elapsed().as_nanos() / iterations
}

fn compare<const RATE: usize>()
where
    shake::Shake<RATE>: Default + ExtendableOutput + Update,
{
    let data = [0xab; 4096];
    let mut expected = [0; 4096];
    let mut storage = [0; 4096];
    for (input_len, output_len, read_chunk) in [
        (32, 64, 113),
        (RATE - 1, RATE + 1, 113),
        (RATE, 2 * RATE, 113),
        (RATE + 1, RATE - 1, 113),
        // Fixed input, output and permutation count. 20-byte reads alternate
        // between word-aligned and half-word cursors. 16 and 24 bracket that
        // call count with aligned cursors, and 40 consumes two nodes at once.
        (74, 800, 16),
        (74, 800, 20),
        (74, 800, 24),
        (74, 800, 40),
        (74, 800, RATE),
        (74, 800, 800),
        (4096, 4096, 113),
        (4096, 4096, 4096),
    ] {
        let input = &data[..input_len];
        let output = &mut storage[..output_len];
        let mut reference = shake::Shake::<RATE>::default();
        reference.update(input);
        reference.finalize_xof().read(&mut expected[..output_len]);

        stream::<Shake<RATE>>(input, output, read_chunk);
        assert_eq!(output, &expected[..output_len]);
        output.fill(0);
        stream::<shake::Shake<RATE>>(input, output, read_chunk);
        assert_eq!(output, &expected[..output_len]);

        let mut shared = [0; 7];
        let mut independent = [0; 7];
        for i in 0..7 {
            if i % 2 == 0 {
                shared[i] = sample::<Shake<RATE>>(input, output, read_chunk);
                independent[i] = sample::<shake::Shake<RATE>>(input, output, read_chunk);
            } else {
                independent[i] = sample::<shake::Shake<RATE>>(input, output, read_chunk);
                shared[i] = sample::<Shake<RATE>>(input, output, read_chunk);
            }
        }
        for (name, mut times) in [("shared", shared), ("reference", independent)] {
            times.sort_unstable();
            println!(
                "{name}-{RATE}-split,{input_len},{output_len},97,{read_chunk},{},{},{}",
                times[0], times[3], times[6]
            );
        }
    }
}

fn main() {
    println!(
        "implementation,input_bytes,output_bytes,update_chunk,read_chunk,min_ns,median_ns,max_ns"
    );
    compare::<168>();
    compare::<136>();
    eprintln!(
        "absorber_bytes={} reader_bytes={}",
        core::mem::size_of::<Shake<136>>(),
        core::mem::size_of::<lean_shake::Shake256Reader>()
    );
}
