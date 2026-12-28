//! Paired signature and hash benchmarks. Timing requires an explicit --run.

mod aws_lc;
mod hashes;
#[path = "../reference.rs"]
mod reference;
#[path = "../suite/sampling.rs"]
mod sampling;

use alloy_primitives::FixedBytes;
use aws_lc_rs::signature as aws;
use chacha20::{
    ChaCha20Rng,
    rand_core::{Rng, SeedableRng},
};
use lean_crypto::{ml_dsa, slh_dsa};
use lean_sphincs as native;
use native::{B256, Message};
use reference_sphincs as upstream;
use sampling::{Case, Measurement};
use serde_json::json;
use std::{collections::BTreeMap, hint::black_box, io};

const KNOWN_ANSWER: &str =
    include_str!("../../../crates/sphincs/tests/vectors/v160/known_answer.hex");

const FIXTURES: usize = 5;
type Inputs = [(B256, Message); FIXTURES];
type Wire = Vec<(Vec<u8>, Vec<u8>)>;

struct Suite {
    pass: u8,
    inputs: Inputs,
    cases: Vec<Case<'static>>,
}

// Public, reproducible streams. All builds and their references use the
// same stream for a given pass, with separate streams for keys and nonces.
fn stream(pass: u8, domain: u8) -> ChaCha20Rng {
    let mut seed = [domain; 32];
    seed[0] = pass;
    ChaCha20Rng::from_seed(seed)
}

fn inputs(pass: u8) -> Inputs {
    let mut rng = stream(pass, 1);
    std::array::from_fn(|_| {
        let (mut seed, mut msg) = (B256::ZERO, Message::ZERO);
        rng.fill_bytes(&mut seed.0);
        rng.fill_bytes(&mut msg.0);
        (seed, msg)
    })
}

impl Suite {
    fn add(&mut self, name: String, items: u64, mut call: impl FnMut() + 'static) {
        self.cases.push(Case {
            name,
            work_items: items,
            operation: Box::new(move |_| call()),
        });
    }

    // Each iteration includes the complete corpus, even when the two implementations
    // calibrate to different batch sizes. All allocations for fixtures are untimed.
    fn keygen<K>(
        &mut self,
        scheme: &str,
        implementation: &str,
        generate: impl Fn(&B256, &mut ChaCha20Rng) -> K + 'static,
    ) -> [K; FIXTURES] {
        let inputs = self.inputs;
        let mut rng = stream(self.pass, 7);
        let keys = inputs.map(|(seed, _)| generate(&seed, &mut rng));
        self.add(
            format!("{scheme}/keygen/{implementation}"),
            inputs.len() as u64,
            move || {
                for (seed, _) in &inputs {
                    black_box(generate(black_box(seed), &mut rng));
                }
            },
        );
        keys
    }

    fn operations<K: 'static, S: AsRef<[u8]>>(
        &mut self,
        scheme: &str,
        implementation: &str,
        keys: [K; FIXTURES],
        public: impl Fn(&K) -> Vec<u8>,
        sign: impl Fn(&K, &B256, &Message, &mut ChaCha20Rng) -> S + 'static,
        verify: impl Fn(&[u8], &Message, &[u8]) -> bool + 'static,
    ) -> Wire {
        let inputs = self.inputs;
        let mut sign_rng = stream(self.pass, 42);
        let wire: Wire = keys
            .iter()
            .zip(inputs)
            .map(|(key, (seed, msg))| {
                let pk = public(key);
                let sig = sign(key, &seed, &msg, &mut sign_rng);
                (pk, sig.as_ref().to_vec())
            })
            .collect();
        let count = inputs.len() as u64;
        self.add(
            format!("{scheme}/sign/{implementation}"),
            count,
            move || {
                for (key, (seed, msg)) in keys.iter().zip(&inputs) {
                    black_box(sign(
                        black_box(key),
                        black_box(seed),
                        black_box(msg),
                        &mut sign_rng,
                    ));
                }
            },
        );
        self.verification(
            format!("{scheme}/verify/{implementation}"),
            &wire,
            inputs.map(|(_, msg)| msg),
            verify,
        );
        wire
    }

    fn verification<const N: usize>(
        &mut self,
        name: String,
        wire: &Wire,
        messages: [FixedBytes<N>; FIXTURES],
        verify: impl Fn(&[u8], &FixedBytes<N>, &[u8]) -> bool + 'static,
    ) {
        assert_eq!(wire.len(), messages.len());
        for ((pk, sig), mut msg) in wire.iter().zip(messages) {
            assert!(verify(pk, &msg, sig), "{name} rejected valid signature");
            msg[0] ^= 1;
            assert!(!verify(pk, &msg, sig), "{name} accepted changed message");
        }
        let encoded = wire.clone();
        self.add(name, messages.len() as u64, move || {
            for ((pk, sig), msg) in encoded.iter().zip(&messages) {
                black_box(verify(black_box(pk), black_box(msg), black_box(sig)));
            }
        });
    }

    fn sphincs(&mut self) {
        // Keep the known-answer and zero-input controls outside the timed corpus.
        for (seed, message, expected) in reference::fixtures() {
            let signature = native::sign(&seed, &message).unwrap();
            assert_eq!(signature, expected);
            assert!(native::verify(
                &native::key_gen(&seed),
                &message,
                signature.as_slice()
            ));
        }
        let name = "leanSPHINCS-160-v1";
        let keys = self.keygen(name, "native", |seed, _| native::key_gen(seed));
        let reference = self.keygen(name, "leanVM", |seed, _| reference::key_gen(seed));
        let ours = self.operations(
            name,
            "native",
            keys,
            |pk| pk.to_vec(),
            |_, seed, msg, _| native::sign(seed, msg).unwrap(),
            |pk, msg, sig| native::verify(&native::PublicKey::from_slice(pk), msg, sig),
        );
        let other = self.operations(
            name,
            "leanVM",
            reference,
            |pk| pk.to_vec(),
            |_, seed, msg, _| reference::sign(seed, msg),
            |pk, msg, sig| reference::verify(&native::PublicKey::from_slice(pk), msg, sig),
        );
        check_pair(name, ours, other);
    }

    fn ml<P: ml_dsa::MlDsaParams + 'static, R: ml_dsa_reference::MlDsaParams + 'static>(
        &mut self,
        name: &str,
        signing: &'static aws::PqdsaSigningAlgorithm,
        verifying: &'static aws::PqdsaVerificationAlgorithm,
    ) {
        use ml_dsa_reference::{self as rust, Keypair};
        let keys = self.keygen(name, "native", |seed, _| {
            ml_dsa::SigningKey::<P>::from_seed(&seed.0)
        });
        let reference = self.keygen(name, "RustCrypto", |seed, _| {
            rust::SigningKey::<R>::from_seed((&seed.0).into())
        });
        let ours = self.operations(
            name,
            "native",
            keys,
            |key| key.verifying_key().as_ref().to_vec(),
            |key, _, msg, _| key.sign_with_context(msg.as_slice(), &[]).unwrap(),
            verify_ml::<P, _>,
        );
        let other = self.operations(
            name,
            "RustCrypto",
            reference,
            |key| key.verifying_key().encode().to_vec(),
            |key, _, msg, _| {
                key.expanded_key()
                    .sign_deterministic(msg.as_slice(), &[])
                    .unwrap()
                    .encode()
            },
            verify_ml_reference::<R, _>,
        );
        aws_lc::register::<P>(self, name, signing, verifying, &ours);
        check_pair(name, ours, other);
    }

    fn slh<P: slh_dsa::SlhDsaParams + 'static, R: slh_dsa_reference::ParameterSet + 'static>(
        &mut self,
        name: &str,
    ) {
        use slh_dsa_reference as rust;
        let keys = self.keygen(name, "native", |_, rng| slh_dsa::SigningKey::<P>::new(rng));
        let reference = self.keygen(name, "RustCrypto", |_, rng| rust::SigningKey::<R>::new(rng));
        let ours = self.operations(
            name,
            "native",
            keys,
            |key| key.verifying_key().as_ref().to_vec(),
            |key, _, msg, _| key.sign_with_context(msg.as_slice(), &[]).unwrap(),
            |pk, msg, sig| {
                slh_dsa::VerifyingKey::<P>::try_from(pk)
                    .unwrap()
                    .verify_with_context(msg.as_slice(), &[], sig)
            },
        );
        let other = self.operations(
            name,
            "RustCrypto",
            reference,
            |key| key.as_ref().to_bytes().to_vec(),
            |key, _, msg, _| {
                key.try_sign_with_context(msg.as_slice(), &[], None)
                    .unwrap()
                    .to_bytes()
            },
            |pk, msg, sig| {
                rust::VerifyingKey::<R>::try_from(pk)
                    .unwrap()
                    .try_verify_with_context(
                        msg.as_slice(),
                        &[],
                        &rust::Signature::<R>::try_from(sig).unwrap(),
                    )
                    .is_ok()
            },
        );
        check_pair(name, ours, other);
    }
}

fn verify_ml<P: ml_dsa::MlDsaParams, const N: usize>(
    pk: &[u8],
    msg: &FixedBytes<N>,
    sig: &[u8],
) -> bool {
    ml_dsa::VerifyingKey::<P>::try_from(pk)
        .unwrap()
        .verify_with_context(msg.as_slice(), &[], sig)
}

fn verify_ml_reference<R: ml_dsa_reference::MlDsaParams, const N: usize>(
    pk: &[u8],
    msg: &FixedBytes<N>,
    sig: &[u8],
) -> bool {
    use ml_dsa_reference as rust;
    let bytes = rust::EncodedVerifyingKey::<R>::try_from(pk).unwrap();
    rust::VerifyingKey::decode(&bytes).verify_with_context(
        msg.as_slice(),
        &[],
        &rust::Signature::<R>::try_from(sig).unwrap(),
    )
}

fn check_pair(name: &str, ours: Wire, other: Wire) {
    // Each verifier already checked its local bytes. Equality makes the inputs
    // interchangeable, including randomized ECDSA under the matched RNG streams.
    for ((key, sig), (other_key, other_sig)) in ours.iter().zip(&other) {
        assert!(key == other_key, "{name}: public key mismatch");
        assert!(sig == other_sig, "{name}: signature mismatch");
    }
    eprintln!("{name}: keygen, sign, verify and changed-message rejection passed");
}

macro_rules! ecdsa {
    ($suite:ident, $name:literal, $curve:ident, $reference:ident) => {{
        use lean_crypto::ecdsa::$curve as curve;
        use signature::{RandomizedSigner, Verifier};
        use $reference::{ecdsa as rust, elliptic_curve::Generate};
        let keys = $suite.keygen($name, "native", |_, rng| curve::key_gen(rng));
        let generated = $suite.keygen($name, "RustCrypto", |_, rng| {
            rust::SigningKey::generate_from_rng(rng)
        });
        // The P-521 samplers consume different numbers of RNG bytes. Cross-import
        // both sets of scalars, then use identical keys for signing and verification.
        for key in generated {
            let imported = curve::SigningKey::from_slice(&key.to_bytes()).unwrap();
            assert_eq!(
                imported.verifying_key().to_sec1_point(false).as_bytes(),
                key.verifying_key().to_sec1_point(false).as_bytes()
            );
        }
        let reference = keys
            .each_ref()
            .map(|key| rust::SigningKey::from_slice(&key.to_bytes()).unwrap());
        let ours = $suite.operations(
            $name,
            "native",
            keys,
            |key| key.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            |key, _, msg, rng| curve::sign(key, msg.as_slice(), rng).unwrap().to_bytes(),
            |pk, msg, sig| curve::verify(pk, msg.as_slice(), sig),
        );
        let other = $suite.operations(
            $name,
            "RustCrypto",
            reference,
            |key| key.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            |key, _, msg, rng| {
                let sig: rust::Signature = key.try_sign_with_rng(rng, msg.as_slice()).unwrap();
                sig.to_bytes()
            },
            |pk, msg, sig| {
                rust::VerifyingKey::from_sec1_bytes(pk)
                    .unwrap()
                    .verify(msg.as_slice(), &rust::Signature::from_slice(sig).unwrap())
                    .is_ok()
            },
        );
        check_pair($name, ours, other);
    }};
}

fn pairs(cases: &[Case<'_>]) -> Vec<(String, [usize; 2])> {
    let mut groups = BTreeMap::new();
    for (i, case) in cases.iter().enumerate() {
        let (name, provider) = case.name.rsplit_once('/').unwrap();
        let group = groups.entry(name).or_insert_with(BTreeMap::new);
        assert!(
            group.insert(provider, i).is_none(),
            "duplicate {}",
            case.name
        );
    }
    let mut pairs = Vec::new();
    for (name, mut providers) in groups {
        let a = providers.remove("native").expect("missing native case");
        assert!(!providers.is_empty(), "missing reference for {name}");
        for b in providers.into_values() {
            assert_eq!(cases[a].work_items, cases[b].work_items, "{name}");
            pairs.push((name.to_owned(), [a, b]));
        }
    }
    pairs
}

fn median(row: &Measurement) -> f64 {
    let mut values: Vec<_> = row.samples.iter().map(|s| s.ns_per_op).collect();
    values.sort_unstable_by(f64::total_cmp);
    values[values.len() / 2]
}

fn main() {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    let run = match args.as_slice() {
        [] => false,
        [arg] if arg == "--check" => false,
        [arg] if arg == "--run" => true,
        _ => {
            eprintln!("Usage: signatures [--check | --run]");
            std::process::exit(2);
        }
    };
    let pass: u8 = std::env::var("BENCH_SIGNATURE_PASS")
        .map_or(0, |value| value.parse().expect("invalid signature pass"));
    let rounds = if pass == 0 { 21 } else { 7 };
    let order_seed = 20261115 + u64::from(pass);
    let mut suite = Suite {
        pass,
        inputs: inputs(pass),
        cases: Vec::new(),
    };
    hashes::register(&mut suite);
    let hashes = suite.cases.len();
    ecdsa!(suite, "P-384", p384, p384_reference);
    ecdsa!(suite, "P-521", p521, p521_reference);
    suite.sphincs();
    suite.ml::<ml_dsa::MlDsa44, ml_dsa_reference::MlDsa44>(
        "ML-DSA-44",
        &aws::ML_DSA_44_SIGNING,
        &aws::ML_DSA_44,
    );
    suite.ml::<ml_dsa::MlDsa65, ml_dsa_reference::MlDsa65>(
        "ML-DSA-65",
        &aws::ML_DSA_65_SIGNING,
        &aws::ML_DSA_65,
    );
    aws_lc::tempo(&mut suite);
    suite.slh::<slh_dsa::Shake128s, slh_dsa_reference::Shake128s>("SLH-DSA-SHAKE-128s");
    suite.slh::<slh_dsa::Shake256s, slh_dsa_reference::Shake256s>("SLH-DSA-SHAKE-256s");
    suite.slh::<slh_dsa::Shake256f, slh_dsa_reference::Shake256f>("SLH-DSA-SHAKE-256f");
    let comparisons = pairs(&suite.cases);
    // Eight profiles, two extra ML-DSA references and two Tempo comparisons.
    assert_eq!(comparisons.len() - hashes / 2, 8 * 3 + 2 * 3 + 2);
    eprintln!(
        "Validated {} pairs ({FIXTURES} fixtures, pass={pass}, shared-shake={}, fast-keccak={}, asm-keccak={}, native-sha2={})",
        comparisons.len(),
        cfg!(feature = "shared-shake"),
        cfg!(feature = "fast-keccak"),
        cfg!(feature = "asm-keccak"),
        cfg!(feature = "native-sha2")
    );
    if !run {
        return;
    }
    let rows = sampling::measure(&mut suite.cases, rounds, 20, 100, order_seed, |_| {});
    let summary = comparisons
        .into_iter()
        .map(|(name, [a, b])| {
            let native = median(&rows[a]);
            let reference = median(&rows[b]);
            json!({
                "case": name, "reference": rows[b].name.rsplit('/').next(),
                "native_median_ns": native, "reference_median_ns": reference,
                "reference_over_native": reference / native
            })
        })
        .collect::<Vec<_>>();
    let env = |name| std::env::var(name).ok();
    let report = json!({
        "pass": pass, "fixture_count": FIXTURES, "rounds": rounds, "order_seed": order_seed,
        "revision": env("BENCH_REVISION"), "binary_sha256": env("BENCH_BINARY_SHA256"),
        "rustc": env("BENCH_RUSTC"), "rustflags": env("RUSTFLAGS"),
        "arch": std::env::consts::ARCH, "cpu": env("BENCH_CPU"),
        "shared_shake": cfg!(feature="shared-shake"), "fast_keccak": cfg!(feature="fast-keccak"),
        "asm_keccak": cfg!(feature="asm-keccak"), "native_sha2": cfg!(feature="native-sha2"),
        "sphincs_batch": hashes::sphincs_backend(),
        "keccak_x4": hashes::batch_backend(), "summary": summary, "measurements": rows
    });
    serde_json::to_writer_pretty(io::stdout().lock(), &report).unwrap();
}

#[test]
fn paired_passes_use_distinct_reproducible_inputs() {
    use std::collections::HashSet;
    let mut seeds = HashSet::new();
    let mut messages = HashSet::new();
    for pass in 1..=4 {
        let corpus = inputs(pass);
        assert_eq!(corpus, inputs(pass));
        for (seed, msg) in corpus {
            assert!(seeds.insert(seed) && messages.insert(msg));
        }
    }
}
