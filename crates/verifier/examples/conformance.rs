//! Run the native VM verifier on the pinned Lean CLI's raw file inputs.

extern crate alloc;

#[allow(
    dead_code,
    unreachable_pub,
    clippy::needless_range_loop,
    clippy::too_many_arguments
)]
#[path = "../src/vm/mod.rs"]
mod vm;

use std::io::{BufRead, Write};

fn run(args: &[&str]) -> Result<String, String> {
    let [program, input, proof] = args else {
        return Err("expected PROGRAM.bin INPUT.bin PROOF.bin".into());
    };
    let read = |path| std::fs::read(path).map_err(|error| format!("{path}: {error}"));
    let program = read(program)?;
    let input = read(input)?;
    let proof = read(proof)?;
    if !program.len().is_multiple_of(8) || input.len() != 32 {
        return Ok("reject input shape".into());
    }
    let words: Vec<_> = program
        .chunks_exact(8)
        .map(|bytes| u64::from_le_bytes(bytes.try_into().unwrap()))
        .collect();
    let result = vm::Bytecode::new(&words, None).and_then(|bytecode| {
        vm::verify_execution(&bytecode, input.as_slice().try_into().unwrap(), &proof)
    });
    Ok(if result.is_ok() { "accept" } else { "reject" }.into())
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args == ["--batch"] {
        let mut output = std::io::stdout().lock();
        for line in std::io::stdin().lock().lines() {
            let line = line.unwrap();
            writeln!(
                output,
                "{}",
                run(&line.split_whitespace().collect::<Vec<_>>())
                    .unwrap_or_else(|error| format!("error {error}"))
            )
            .unwrap();
            output.flush().unwrap();
        }
    } else {
        match run(&args.iter().map(String::as_str).collect::<Vec<_>>()) {
            Ok(result) => println!("{result}"),
            Err(error) => {
                eprintln!("{error}");
                std::process::exit(2);
            }
        }
    }
}
