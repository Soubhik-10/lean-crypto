//! Export production results for comparison with the pinned executable Lean statement.

mod common;

use alloy_primitives::{FixedBytes, hex};
use lean_sphincs::{B256, Message, PublicKey, SIGNATURE_BYTES, key_gen, sign, verify};
use serde_json::json;
use std::{env, fs, path::PathBuf};

struct Corpus {
    root: PathBuf,
    cases: Vec<serde_json::Value>,
}

impl Corpus {
    fn add(&mut self, kind: &str, name: &str, fields: &[(&str, String)], output: Option<String>) {
        assert!(name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-'));
        let directory = self
            .root
            .join("lean_sphincs/tests/lean_sphincs/ethlib")
            .join(kind)
            .join(name);
        fs::create_dir_all(&directory).unwrap();
        let mut yaml = String::new();
        for (key, value) in fields {
            yaml.push_str(&format!("{key}: '{value}'\n"));
        }
        yaml.push_str(&output.map_or_else(
            || "output: null\n".to_owned(),
            |v| format!("output: '{v}'\n"),
        ));
        let path = directory.join("data.yaml");
        assert!(!path.exists(), "duplicate case: {kind}/{name}");
        fs::write(path, yaml).unwrap();
        self.cases.push(json!({"kind": kind, "name": name}));
    }

    fn verification(&mut self, name: &str, key: &PublicKey, message: &Message, signature: &[u8]) {
        let accepted = verify(key, message, signature);
        let output = if signature.len() == SIGNATURE_BYTES {
            Some(accepted.to_string())
        } else {
            assert!(!accepted);
            None
        };
        self.add(
            "verify",
            name,
            &[
                ("public_key", format!("{key:#x}")),
                ("message", format!("{message:#x}")),
                ("signature", format!("0x{}", hex::encode(signature))),
            ],
            output,
        );
    }
}

fn random_bytes<const N: usize>(state: &mut u64) -> FixedBytes<N> {
    FixedBytes::new(core::array::from_fn(|_| {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state as u8
    }))
}

#[test]
#[ignore = "requires FORMAL_CASES_DIR and the compiled Lean models"]
fn export_lean_conformance_cases() {
    let root = PathBuf::from(env::var_os("FORMAL_CASES_DIR").expect("set FORMAL_CASES_DIR"));
    fs::create_dir_all(&root).unwrap();
    assert!(
        fs::read_dir(&root).unwrap().next().is_none(),
        "output directory must be empty"
    );
    let generated: usize = env::var("FORMAL_CASES")
        .unwrap_or_else(|_| "2".into())
        .parse()
        .unwrap();
    assert!((1..=16).contains(&generated));
    let seed = env::var("FORMAL_SEED").unwrap_or_else(|_| "31e62d70b58a940f".into());
    let mut state = u64::from_str_radix(seed.strip_prefix("0x").unwrap_or(&seed), 16).unwrap();
    assert_ne!(state, 0);
    let initial_state = state;
    let mut corpus = Corpus {
        root,
        cases: Vec::new(),
    };
    let (key, message, signature) = common::known_answer();
    corpus.verification("pinned-valid", &key, &message, &signature);
    for (index, line) in include_str!("vectors/known_answer_rejects.hex")
        .lines()
        .enumerate()
    {
        let (_, fields) = line.split_once(' ').unwrap();
        let bytes = hex::decode(fields.replace(' ', "")).unwrap();
        let (key, rest) = bytes.split_at(36);
        let (message, signature) = rest.split_at(36);
        corpus.verification(
            &format!("pinned-reject-{index}"),
            &PublicKey::try_from(key).unwrap(),
            &Message::try_from(message).unwrap(),
            signature,
        );
    }

    for index in 0..generated {
        let seed: B256 = random_bytes(&mut state);
        let message: Message = random_bytes(&mut state);
        let key = key_gen(&seed);
        let signature = sign(&seed, &message).unwrap();
        corpus.add(
            "key_gen",
            &format!("generated-{index}"),
            &[("seed", format!("{seed:#x}"))],
            Some(format!("{key:#x}")),
        );
        corpus.add(
            "sign",
            &format!("generated-{index}"),
            &[
                ("seed", format!("{seed:#x}")),
                ("message", format!("{message:#x}")),
            ],
            Some(format!("0x{}", hex::encode(signature))),
        );
        corpus.verification(
            &format!("generated-{index}-valid"),
            &key,
            &message,
            signature.as_slice(),
        );

        // Both sides of every serialized node boundary, including the final WOTS window.
        let mut offsets = vec![0, SIGNATURE_BYTES - 1];
        for boundary in (18..=5562).step_by(18) {
            offsets.extend([boundary - 1, boundary]);
        }
        for (counter, height) in [(5562, 8), (7006, 8), (8450, 10)] {
            offsets.extend([counter, counter + 3]);
            for boundary in (counter + 4..counter + 4 + (72 + height) * 18).step_by(18) {
                offsets.extend([boundary - 1, boundary]);
            }
        }
        offsets.sort_unstable();
        offsets.dedup();
        for offset in offsets {
            let mut altered = signature;
            altered[offset] ^= 1;
            corpus.verification(
                &format!("generated-{index}-signature-{offset}"),
                &key,
                &message,
                altered.as_slice(),
            );
        }
        for offset in [0, 17, 18, 35] {
            let mut altered_key = key;
            altered_key[offset] ^= 1;
            corpus.verification(
                &format!("generated-{index}-key-{offset}"),
                &altered_key,
                &message,
                signature.as_slice(),
            );
            let mut altered_message = message;
            altered_message[offset] ^= 1;
            corpus.verification(
                &format!("generated-{index}-message-{offset}"),
                &key,
                &altered_message,
                signature.as_slice(),
            );
        }
        for length in [
            0,
            1,
            17,
            18,
            5561,
            5562,
            7005,
            7006,
            8449,
            8450,
            SIGNATURE_BYTES - 1,
        ] {
            corpus.verification(
                &format!("generated-{index}-truncated-{length}"),
                &key,
                &message,
                &signature[..length],
            );
        }
        let mut trailing = signature.to_vec();
        trailing.push(0);
        corpus.verification(
            &format!("generated-{index}-trailing"),
            &key,
            &message,
            &trailing,
        );
        corpus.verification(
            &format!("generated-{index}-zero"),
            &key,
            &message,
            &[0; SIGNATURE_BYTES],
        );
    }
    let manifest = json!({
        "schema_version": 1, "generated_cases": generated,
        "seed": format!("{initial_state:016x}"), "architecture": env::consts::ARCH,
        "avx2": cfg!(target_feature = "avx2"), "asm_keccak": cfg!(feature = "asm-keccak"),
        "cases": corpus.cases,
    });
    fs::write(
        corpus.root.join("manifest.json"),
        serde_json::to_vec_pretty(&manifest).unwrap(),
    )
    .unwrap();
    println!(
        "Exported {} cases; seed {initial_state:016x}",
        manifest["cases"].as_array().unwrap().len()
    );
}
