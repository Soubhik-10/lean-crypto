mod inventory;

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

const CONTRACTS: &str = include_str!("../contracts.txt");
// Integrated source revision reviewed against the evidence listed in .github/ci.md.
const REVIEWED: &str = "9a020e691541070ba1b95d608400901a8c94a6a6";
const BETA_AUDIT: &str = "formal/RustCrypto/Audit/Source.lean";
type Names = BTreeSet<String>;
type Cache = BTreeMap<String, Names>;

fn git(args: &[&str]) -> String {
    let output = Command::new("git")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args(args)
        .output()
        .expect("run git");
    assert!(
        output.status.success(),
        "git failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("expected UTF-8 Git data")
}

// Only a successful full nightly on main can advance the reviewed baseline.
// Changes to the proof gates themselves require reviewing the map again.
fn evidence() -> String {
    if let Ok(sha) = std::env::var("PROOF_SHA")
        && sha.len() == 40
        && sha.bytes().all(|b| b.is_ascii_hexdigit())
        && git(&["merge-base", REVIEWED, &sha]).trim() == REVIEWED
        && git(&[
            "diff",
            "--name-only",
            REVIEWED,
            &sha,
            "--",
            ".github/workflows/formal.yml",
            ".github/workflows/sphincs-source.yml",
            BETA_AUDIT,
            "formal/V160/Audit.lean",
            "formal/Dsa/Audit.lean",
            "formal/Dsa/Native/Audit.lean",
            "formal/Dsa/Native/required",
        ])
        .is_empty()
    {
        return sha;
    }
    REVIEWED.into()
}

// Never check out the PR, expand its macros, or invoke its build scripts.
fn definitions(rev: &str, cache: &mut Cache) -> Names {
    let tree = git(&["ls-tree", "-rz", rev, "--", "crates/"]);
    let mut result = Names::new();
    for entry in tree.split_terminator('\0') {
        let (meta, path) = entry.split_once('\t').unwrap();
        let path = path.strip_prefix("crates/").unwrap();
        let Some((krate, file)) = path.split_once("/src/") else {
            continue;
        };
        if !meta.starts_with("100") || !file.ends_with(".rs") || krate.contains('/') {
            continue;
        }
        if matches!(krate, "aggregation" | "verifier") {
            continue;
        }
        // These out-of-line modules have #[cfg(test)] on their declarations.
        if matches!(
            path,
            "sphincs/src/formal_tests.rs" | "slh-dsa/src/algorithm/wots_experiment.rs"
        ) {
            continue;
        }
        assert!(
            krate
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"-_".contains(&b))
        );
        let oid = meta.split_whitespace().last().unwrap();
        let names = cache.entry(oid.into()).or_insert_with(|| {
            inventory::functions(&git(&["cat-file", "blob", oid]))
                .unwrap_or_else(|err| panic!("cannot parse {oid}: {err}"))
        });
        result.extend(names.iter().map(|name| format!("{path}:{name}")));
    }
    result
}

fn contracts() -> impl Iterator<Item = (&'static str, &'static str, &'static str)> {
    CONTRACTS
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let mut fields = line.split_whitespace();
            let item = (
                fields.next().unwrap(),
                fields.next().unwrap(),
                fields.next().unwrap(),
            );
            assert!(fields.next().is_none());
            item
        })
}

// A dependency or checker change can invalidate even an unchanged function.
fn affected(theorem: &str, path: &str) -> bool {
    if path.ends_with(".md") {
        return false;
    }
    if matches!(
        path,
        "Cargo.lock"
            | "Cargo.toml"
            | "formal/lean-toolchain"
            | "formal/lakefile.toml"
            | "formal/lake-manifest.json"
            | ".github/workflows/formal.yml"
    ) || path.starts_with(".cargo/")
    {
        return true;
    }
    // The three source checkers compile selected modules, never the umbrella import.
    if path == "formal/LeanCrypto.lean" {
        return false;
    }
    if let Some(module) = path.strip_prefix("formal/LeanCrypto/") {
        return match module {
            "Bytes.lean" | "BigEndian.lean" | "Merkle.lean" => true,
            "Audit.lean" => !theorem.starts_with("V160."),
            "Signature.lean" => !theorem.starts_with("Rust"),
            "Hash.lean" | "OrderedPrefix.lean" => theorem.starts_with("Rust"),
            _ => false,
        };
    }
    let crate_input = |name: &str| {
        path.strip_prefix("crates/")
            .and_then(|p| p.strip_prefix(name))
            .is_some_and(|p| p.starts_with("/src/") || matches!(p, "/Cargo.toml" | "/build.rs"))
    };
    if theorem.starts_with("Dsa.") {
        return ["crypto", "ml-dsa", "slh-dsa", "keccak-lanes"]
            .into_iter()
            .any(crate_input)
            || path.starts_with("formal/Dsa/")
            || matches!(
                path,
                "scripts/check_dsa.py" | "scripts/dsa_mir.py" | "scripts/dsa_native_mir.py"
            );
    }
    if path.starts_with("formal/Adapters/") {
        return theorem.starts_with("V160.") && path == "formal/Adapters/V160.lean";
    }
    if path.starts_with("formal/V160/")
        || path.starts_with("crates/sphincs/src/v160/")
        || path == "scripts/check_sphincs_v160.py"
    {
        return theorem.starts_with("V160.");
    }
    crate_input("sphincs")
        || path == ".github/workflows/sphincs-source.yml"
        || (path.starts_with("formal/")
            && !path.starts_with("formal/Dsa/")
            && !path.starts_with("formal/Verifier/"))
        || (path.starts_with("scripts/")
            && (path.contains("sphincs") || path.starts_with("scripts/prepare_")))
}

#[derive(Default)]
struct Coverage {
    total: usize,
    covered: usize,
    pending: usize,
}

impl Coverage {
    fn percent(&self) -> f64 {
        100.0 * self.covered as f64 / self.total.max(1) as f64
    }

    fn count(&mut self, covered: bool, pending: bool) {
        self.total += 1;
        self.covered += usize::from(covered);
        self.pending += usize::from(pending && !covered);
    }
}

#[derive(Default)]
struct Report {
    all: Coverage,
    crates: BTreeMap<String, Coverage>,
    beta: usize,
    v160: usize,
}

fn report(names: &Names, changed: &str, beta: bool) -> Report {
    let mut report = Report::default();
    let mut covered = Names::new();
    let mut pending = Names::new();
    for (path, name, theorem) in contracts() {
        // Shared file and function names survive the retirement of the beta.3 signer.
        if !beta && theorem.starts_with("Rust") {
            continue;
        }
        let id = format!("{path}:{name}");
        if !names.contains(&id) {
            continue;
        }
        if changed.split_terminator('\0').any(|p| affected(theorem, p)) {
            pending.insert(id);
        } else {
            covered.insert(id);
            report.beta += usize::from(theorem.starts_with("Rust"));
            report.v160 += usize::from(theorem.starts_with("V160."));
        }
    }
    for id in names {
        let krate = id.split_once('/').unwrap().0;
        let (yes, stale) = (covered.contains(id), pending.contains(id));
        report.all.count(yes, stale);
        report
            .crates
            .entry(krate.into())
            .or_default()
            .count(yes, stale);
    }
    report
}

fn main() {
    let mut args = std::env::args().skip(1);
    let evidence = evidence();
    let mut cache = Cache::new();
    let mut read = |rev: String| {
        let diff = git(&[
            "diff",
            "--no-ext-diff",
            "--no-renames",
            "--name-only",
            "-z",
            &evidence,
            &rev,
            "--",
        ]);
        let names = definitions(&rev, &mut cache);
        let beta = names.contains("sphincs/src/lib.rs:verify")
            && !git(&["ls-tree", &rev, "--", BETA_AUDIT]).is_empty();
        report(&names, &diff, beta)
    };
    let base = read(args.next().expect("merge base"));
    let head = read(args.next().expect("PR head"));
    let (before, now) = (&base.all, &head.all);
    println!("<!-- lean-coverage-report -->");
    println!("### Rust formal verification coverage\n");
    print!(
        "**{} of {} Rust function definitions in scope ({:.1}%)** have at least one source-linked Lean contract. ",
        now.covered,
        now.total,
        now.percent()
    );
    if (now.covered, now.total) == (before.covered, before.total) {
        println!("Coverage is unchanged by this PR.\n");
    } else {
        println!(
            "The merge base had {} of {} ({:.1}%).\n",
            before.covered,
            before.total,
            before.percent()
        );
    }
    println!("| Crate | Covered / total | Coverage | No mapped proof | Pending recheck |");
    println!("| :--- | ---: | ---: | ---: | ---: |");
    for (krate, c) in &head.crates {
        println!(
            "| `lean-{krate}` | {} / {} | {:.1}% | {} | {} |",
            c.covered,
            c.total,
            c.percent(),
            c.total - c.covered - c.pending,
            c.pending
        );
    }
    println!();
    if now.pending > 0 {
        println!(
            "Changes to proof inputs put {} definitions pending recheck. They are excluded from the covered count.\n",
            now.pending
        );
    }
    if head.beta > 0 {
        println!(
            "leanSPHINCS covers {} definitions for beta.3 and {} for 160-v1. Shared definitions count once. \
            The 160-v1 proofs cover selected scalar AArch64 operations.\n",
            head.beta, head.v160
        );
    } else if head.v160 > 0 {
        println!(
            "The 160-v1 scalar AArch64 contracts cover {} leanSPHINCS definitions.\n",
            head.v160
        );
    }
    println!(
        "A contract can cover one property or target. DSA proofs cover delegation and selected native operations. \
        Tests and handwritten models alone are excluded. Evidence revision `{:.8}`.",
        evidence
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reviewed_bindings_exist_in_rust_and_the_required_audits() {
        let names = definitions(REVIEWED, &mut Cache::new());
        assert!(
            !names
                .iter()
                .any(|id| id.starts_with("aggregation/") || id.starts_with("verifier/"))
        );
        let mut seen = BTreeSet::new();
        let mut required = Names::new();
        for file in ["RustCrypto/Audit/Source", "V160/Audit", "Dsa/Native/Audit"] {
            let audit = git(&["show", &format!("{REVIEWED}:formal/{file}.lean")]);
            required.extend(
                audit
                    .split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.')
                    .map(str::to_string),
            );
        }
        // These two names are built dynamically by the DSA audit loops.
        for (file, name) in [
            ("Dsa/MlDsa44", "traits"),
            ("Dsa/Native/SlhDsaShake128s", "core"),
        ] {
            let module = git(&["show", &format!("{REVIEWED}:formal/{file}.lean")]);
            assert!(module.contains(&format!("theorem {name} ")));
            required.insert(format!("{}.{name}", file.replace('/', ".")));
        }
        for (path, name, theorem) in contracts() {
            let id = format!("{path}:{name}");
            assert!(names.contains(&id), "{id}");
            assert!(required.contains(theorem), "{theorem}");
            assert!(
                seen.insert((id, theorem.starts_with("V160."))),
                "{path}:{name}"
            );
        }
    }

    #[test]
    fn counts_shared_definitions_once_and_withholds_stale_claims() {
        let mut names = Names::from([
            "sphincs/src/signature.rs:take".into(),
            "sphincs/src/v160/mod.rs:verify".into(),
            "ml-dsa/src/native/polynomial.rs:center".into(),
            "ecdsa/src/api.rs:other".into(),
        ]);
        let shared = report(
            &names,
            "formal/Adapters/Sha2.lean\0formal/LeanCrypto.lean\0formal/LeanCrypto/Shake.lean\0",
            true,
        );
        assert_eq!(
            (
                shared.all.covered,
                shared.all.pending,
                shared.beta,
                shared.v160
            ),
            (3, 0, 1, 2)
        );
        let signature = report(&names, "formal/LeanCrypto/Signature.lean\0", true);
        assert_eq!((signature.all.covered, signature.all.pending), (1, 2));
        let changed = "crates/sphincs/src/v160/mod.rs\0crates/ml-dsa/README.md\0";
        let legacy = report(&names, changed, true);
        assert_eq!(
            (legacy.all.covered, legacy.all.total, legacy.all.pending),
            (2, 4, 1)
        );
        assert_eq!(legacy.crates["ecdsa"].covered, 0);
        assert_eq!((legacy.beta, legacy.v160), (1, 0));

        // The old certificate for encode must contribute neither coverage nor a pending check.
        names.insert("sphincs/src/hash.rs:encode".into());
        let vm = report(
            &names,
            "crates/aggregation/src/prover.rs\0crates/verifier/reference.json\0formal/Verifier/Axioms.lean\0",
            false,
        );
        assert_eq!((vm.beta, vm.v160, vm.all.pending), (0, 2, 0));
        for diff in [changed, "crates/sphincs/src/lib.rs\0"] {
            let current = report(&names, diff, false);
            assert_eq!((current.all.covered, current.all.pending), (1, 2));
        }
    }
}
