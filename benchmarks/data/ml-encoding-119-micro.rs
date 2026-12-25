// Include inside native::algorithm::tests at b30c37a; see ml-encoding-119.md.
#[test]
#[ignore]
fn encoding_latency() {
    extern crate std;
    use std::{hint::black_box, time::Instant};
    fn measure<T>(name: &str, mut run: impl FnMut() -> T) {
        let mut samples = [0; 9];
        for sample in &mut samples {
            let start = Instant::now();
            for _ in 0..20_000 {
                black_box(run());
            }
            *sample = start.elapsed().as_nanos() / 20_000;
        }
        samples.sort_unstable();
        std::println!("{name},{},{},{}", samples[4], samples[0], samples[8]);
    }
    fn scalar_pack(dst: &mut [u8], bits: usize, values: &[u32; N]) {
        let (mut buffer, mut pending) = (0, 0);
        let mut bytes = dst.iter_mut();
        for &value in values {
            buffer |= value << pending;
            pending += bits;
            while pending >= 8 {
                *bytes.next().unwrap() = buffer as u8;
                buffer >>= 8;
                pending -= 8;
            }
        }
    }
    fn scalar_unpack(src: &[u8], bits: usize, dst: &mut [i32; N]) {
        let (mut buffer, mut pending) = (0, 0);
        let mut bytes = src.iter().copied();
        for value in dst {
            while pending < bits {
                buffer |= u32::from(bytes.next().unwrap()) << pending;
                pending += 8;
            }
            *value = (buffer & ((1 << bits) - 1)) as i32;
            buffer >>= bits;
            pending -= bits;
        }
    }
    fn codecs<const BITS: usize>() {
        let bits = BITS;
        let values = array::from_fn(|i| (i as u32 * 7949) & ((1 << bits) - 1));
        let mut bytes = [0; N * 20 / 8];
        let bytes = &mut bytes[..N * bits / 8];
        measure(&std::format!("pack{bits}/scalar"), || {
            scalar_pack(black_box(bytes), bits, black_box(&values));
        });
        measure(&std::format!("pack{bits}/group"), || {
            let values = black_box(&values);
            pack(black_box(bytes), bits, |i| values[i]);
        });
        let mut decoded = [0; N];
        measure(&std::format!("unpack{bits}/scalar"), || {
            scalar_unpack(black_box(bytes), bits, black_box(&mut decoded));
        });
        measure(&std::format!("unpack{bits}/group"), || {
            unpack(black_box(bytes), bits, |i, value| decoded[i] = value);
            black_box(&decoded);
        });
    }
    codecs::<4>();
    codecs::<6>();
    codecs::<10>();
    codecs::<18>();
    codecs::<20>();
    fn hints<const GAMMA2: i32>() {
        let poly = Poly(array::from_fn(|i| i as i32 * (Q / N as i32)));
        let positions: [u8; 40] = array::from_fn(|i| (i * 6) as u8);
        let mut bytes = [0; N * 6 / 8];
        let bytes = &mut bytes[..N * w1_bits::<GAMMA2>() / 8];
        measure(&std::format!("hints{GAMMA2}/two-pass"), || {
            let poly = black_box(&poly);
            let mut high: [u8; N] = array::from_fn(|i| decompose::<GAMMA2>(poly.0[i]).0 as u8);
            let modulus = (Q - 1) / (2 * GAMMA2);
            for &position in black_box(&positions) {
                let (value, low) = decompose::<GAMMA2>(poly.0[usize::from(position)]);
                high[usize::from(position)] = if low > 0 {
                    ((value + 1) % modulus) as u8
                } else {
                    ((value + modulus - 1) % modulus) as u8
                };
            }
            pack(black_box(bytes), w1_bits::<GAMMA2>(), |i| {
                u32::from(high[i])
            });
        });
        measure(&std::format!("hints{GAMMA2}/stream"), || {
            pack_high_bits::<GAMMA2>(black_box(bytes), black_box(&poly), black_box(&positions));
        });
    }
    hints::<95_232>();
    hints::<261_888>();
}
