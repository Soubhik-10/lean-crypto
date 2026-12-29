use ::shake::{ExtendableOutput, Update, XofReader};
use divan::{Bencher, black_box};

fn stream<H: Default + Update + ExtendableOutput>(chunk: usize, output: &mut [u8]) {
    let mut state = H::default();
    state.update(black_box(&[0x42; 74]));
    let mut reader = state.finalize_xof();
    for bytes in output.chunks_mut(chunk) {
        reader.read(bytes);
    }
}

fn measure<H: Default + Update + ExtendableOutput, R: Default + Update + ExtendableOutput>(
    bencher: Bencher,
    chunk: usize,
) {
    let mut output = [0; 800];
    let mut expected = [0; 800];
    stream::<H>(chunk, &mut output);
    stream::<R>(800, &mut expected);
    assert_eq!(output, expected);
    bencher.bench_local(|| {
        stream::<H>(black_box(chunk), &mut output);
        black_box(&output);
    });
}

#[divan::bench(args = [16, 20, 24, 40, 168, 800])]
fn in_house_shake128_read(bencher: Bencher, chunk: usize) {
    measure::<lean_shake::Shake128, ::shake::Shake128>(bencher, chunk);
}

#[divan::bench(args = [16, 20, 24, 40, 136, 800])]
fn in_house_shake256_read(bencher: Bencher, chunk: usize) {
    measure::<lean_shake::Shake256, ::shake::Shake256>(bencher, chunk);
}

#[divan::bench(args = [16, 20, 24, 40, 168, 800])]
fn rustcrypto_shake128_read(bencher: Bencher, chunk: usize) {
    measure::<::shake::Shake128, lean_shake::Shake128>(bencher, chunk);
}

#[divan::bench(args = [16, 20, 24, 40, 136, 800])]
fn rustcrypto_shake256_read(bencher: Bencher, chunk: usize) {
    measure::<::shake::Shake256, lean_shake::Shake256>(bencher, chunk);
}
