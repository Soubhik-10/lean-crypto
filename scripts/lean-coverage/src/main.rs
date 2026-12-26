mod inventory;

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

const CONTRACTS: &str = include_str!("../contracts.txt");
// Integrated source revision reviewed against the evidence listed in .github/ci.md.
const REVIEWED: &str = "9a020e691541070ba1b95d608400901a8c94a6a6";
const BETA_AUDIT: &str = "formal/RustCrypto/Audit/Source.lean";
type Names = BTreeSet<String>;
type Cache = BTreeMap<String, Names>;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Group {
    Beta,
    V160,
    Dsa,
}

const GROUPS: [Group; 3] = [Group::Beta, Group::V160, Group::Dsa];

impl Group {
    fn of(theorem: &str) -> Self {
        if theorem.starts_with("Rust") {
            Self::Beta
        } else if theorem.starts_with("V160.") {
            Self::V160
        } else {
            assert!(theorem.starts_with("Dsa."), "unknown contract {theorem}");
            Self::Dsa
        }
    }
}

fn gated_groups(path: &str) -> Option<&'static [Group]> {
    match path {
        ".github/workflows/formal.yml" => Some(&GROUPS),
        ".github/workflows/sphincs-source.yml" => Some(&[Group::Beta, Group::V160]),
        BETA_AUDIT => Some(&[Group::Beta]),
        "formal/V160/Audit.lean" => Some(&[Group::V160]),
        "formal/Dsa/Audit.lean" | "formal/Dsa/Native/Audit.lean" | "formal/Dsa/Native/required" => {
            Some(&[Group::Dsa])
        }
        _ if path.starts_with("formal/Dsa/Native/required/") => Some(&[Group::Dsa]),
        _ => None,
    }
}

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

fn diff(from: &str, to: &str) -> String {
    git(&[
        "diff",
        "--no-ext-diff",
        "--no-renames",
        "--name-only",
        "-z",
        from,
        to,
        "--",
    ])
}

// The workflow supplies the latest successful full scheduled run on main.
fn evidence(sha: &str) -> BTreeMap<Group, &str> {
    let nightly = if sha.len() == 40
        && sha.bytes().all(|b| b.is_ascii_hexdigit())
        && git(&["merge-base", REVIEWED, sha]).trim() == REVIEWED
    {
        sha
    } else {
        REVIEWED
    };
    let changed = diff(REVIEWED, nightly);
    GROUPS
        .into_iter()
        .map(|group| {
            let review = status(group, &changed) == Status::Review;
            (group, if review { REVIEWED } else { nightly })
        })
        .collect()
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
fn affected(group: Group, path: &str) -> bool {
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
            "Audit.lean" => group != Group::V160,
            "Signature.lean" => group != Group::Beta,
            "Hash.lean" | "OrderedPrefix.lean" => group == Group::Beta,
            _ => false,
        };
    }
    let crate_input = |name: &str| {
        path.strip_prefix("crates/")
            .and_then(|p| p.strip_prefix(name))
            .is_some_and(|p| p.starts_with("/src/") || matches!(p, "/Cargo.toml" | "/build.rs"))
    };
    if group == Group::Dsa {
        return ["crypto", "ml-dsa", "slh-dsa", "keccak-lanes"]
            .into_iter()
            .any(crate_input)
            || path.starts_with("formal/Dsa/")
            || matches!(path, "scripts/check_dsa.py" | "scripts/check_lean_library.py")
            || (path.starts_with("scripts/dsa_") && path.ends_with(".py"));
    }
    if path.starts_with("formal/Adapters/") {
        return group == Group::V160 && path == "formal/Adapters/V160.lean";
    }
    if path.starts_with("formal/V160/")
        || path.starts_with("crates/sphincs/src/v160/")
        || path == "scripts/check_sphincs_v160.py"
    {
        return group == Group::V160;
    }
    crate_input("sphincs")
        || (path.starts_with("formal/")
            && !path.starts_with("formal/Dsa/")
            && !path.starts_with("formal/Verifier/"))
        || (path.starts_with("scripts/")
            && (path.contains("sphincs") || path.starts_with("scripts/prepare_")))
}

// For a shared definition a current contract wins, then one a nightly can refresh.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Status {
    Review,
    Pending,
    Covered,
}

fn status(group: Group, changed: &str) -> Status {
    let mut status = Status::Covered;
    for path in changed.split_terminator('\0') {
        if let Some(groups) = gated_groups(path) {
            if groups.contains(&group) {
                return Status::Review;
            }
        } else if affected(group, path) {
            status = Status::Pending;
        }
    }
    status
}

#[derive(Default, PartialEq, Eq)]
struct Coverage {
    total: usize,
    covered: usize,
    pending: usize,
    review: usize,
}

impl Coverage {
    fn percent(&self) -> f64 {
        100.0 * self.covered as f64 / self.total.max(1) as f64
    }

    fn count(&mut self, status: Option<Status>) {
        self.total += 1;
        self.covered += usize::from(status == Some(Status::Covered));
        self.pending += usize::from(status == Some(Status::Pending));
        self.review += usize::from(status == Some(Status::Review));
    }
}

#[derive(Default)]
struct Report {
    all: Coverage,
    crates: BTreeMap<String, Coverage>,
    groups: BTreeMap<Group, Status>,
    beta: usize,
    v160: usize,
}

fn report(names: &Names, beta: bool, mut check: impl FnMut(Group) -> Status) -> Report {
    let mut report = Report::default();
    let mut claims = BTreeMap::<String, Status>::new();
    for (path, name, theorem) in contracts() {
        let group = Group::of(theorem);
        // Shared file and function names survive the retirement of the beta.3 signer.
        if !beta && group == Group::Beta {
            continue;
        }
        let id = format!("{path}:{name}");
        if !names.contains(&id) {
            continue;
        }
        let state = *report.groups.entry(group).or_insert_with(|| check(group));
        claims
            .entry(id)
            .and_modify(|s| *s = (*s).max(state))
            .or_insert(state);
        if state == Status::Covered {
            report.beta += usize::from(group == Group::Beta);
            report.v160 += usize::from(group == Group::V160);
        }
    }
    for id in names {
        let krate = id.split_once('/').unwrap().0;
        let state = claims.get(id).copied();
        report.all.count(state);
        report.crates.entry(krate.into()).or_default().count(state);
    }
    report
}

fn compare(rev: &str, evidence: &BTreeMap<Group, &str>, cache: &mut Cache) -> Report {
    let names = definitions(rev, cache);
    let beta = names.contains("sphincs/src/lib.rs:verify")
        && !git(&["ls-tree", rev, "--", BETA_AUDIT]).is_empty();
    let mut diffs = BTreeMap::new();
    report(&names, beta, |group| {
        let sha = evidence[&group];
        let changed = diffs.entry(sha).or_insert_with(|| diff(sha, rev));
        status(group, changed)
    })
}

fn main() {
    let mut args = std::env::args().skip(1);
    let nightly = std::env::var("PROOF_SHA").unwrap_or_default();
    let evidence = evidence(&nightly);
    let mut cache = Cache::new();
    let base = compare(&args.next().expect("merge base"), &evidence, &mut cache);
    let head = compare(&args.next().expect("PR head"), &evidence, &mut cache);
    let (before, now) = (&base.all, &head.all);
    println!("<!-- lean-coverage-report -->");
    println!("### Rust formal verification coverage\n");
    print!(
        "**{} of {} Rust function definitions in scope ({:.1}%)** have at least one source-linked Lean contract. ",
        now.covered,
        now.total,
        now.percent()
    );
    if now == before {
        println!("Coverage is unchanged by this PR.\n");
    } else {
        println!(
            "The merge base had {} of {} ({:.1}%).\n",
            before.covered,
            before.total,
            before.percent()
        );
    }
    println!(
        "| Crate | Covered / total | Coverage | No mapped proof | Awaiting nightly | Needs map review |"
    );
    println!("| :--- | ---: | ---: | ---: | ---: | ---: |");
    for (krate, c) in &head.crates {
        println!(
            "| `lean-{krate}` | {} / {} | {:.1}% | {} | {} | {} |",
            c.covered,
            c.total,
            c.percent(),
            c.total - c.covered - c.pending - c.review,
            c.pending,
            c.review
        );
    }
    println!();
    println!("| Proof group | Evidence revision | Status |");
    println!("| :--- | :--- | :--- |");
    for (group, state) in &head.groups {
        let name = match group {
            Group::Beta => "leanSPHINCS beta.3",
            Group::V160 => "leanSPHINCS 160-v1",
            Group::Dsa => "DSA",
        };
        let label = match state {
            Status::Covered => "Current",
            Status::Pending => "Awaiting nightly",
            Status::Review => "Gate changed, review theorem map",
        };
        println!("| {name} | `{:.8}` | {label} |", evidence[group]);
    }
    println!();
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
        Tests and handwritten models alone are excluded."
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
            assert!(seen.insert((id, Group::of(theorem))), "{path}:{name}");
        }
    }

    #[test]
    fn nightly_refreshes_only_groups_with_reviewed_gates() {
        // Simulate a successful nightly after Cargo.lock and the 160-v1 audit changed.
        let rev = "bc51cd4b159137f2e20ce06ba08e1897b7e9cdf3";
        let mut cache = Cache::new();
        let before = compare(rev, &evidence(""), &mut cache);
        assert_eq!(before.all.covered, 0);
        assert_eq!(before.groups[&Group::Beta], Status::Pending);
        assert_eq!(before.groups[&Group::Dsa], Status::Pending);
        assert_eq!(before.groups[&Group::V160], Status::Review);

        let revisions = evidence(rev);
        assert_eq!(revisions[&Group::Beta], rev);
        assert_eq!(revisions[&Group::Dsa], rev);
        assert_eq!(revisions[&Group::V160], REVIEWED);
        let after = compare(rev, &revisions, &mut cache);
        assert_eq!(after.groups[&Group::Beta], Status::Covered);
        assert_eq!(after.groups[&Group::Dsa], Status::Covered);
        assert_eq!(after.groups[&Group::V160], Status::Review);
        assert_eq!(after.all.pending, 0);
        assert_eq!(after.all.covered, before.all.pending);
        // Shared SPHINCS functions count once under beta.3. Only the two 160-only
        // definitions still need a map review.
        assert_eq!((before.all.review, after.all.review), (2, 2));
    }

    #[test]
    fn counts_shared_definitions_once_and_withholds_stale_claims() {
        let check =
            |names: &Names, changed: &str, beta| report(names, beta, |group| status(group, changed));
        let mut names = Names::from([
            "sphincs/src/signature.rs:take".into(),
            "sphincs/src/v160/mod.rs:verify".into(),
            "ml-dsa/src/native/polynomial.rs:center".into(),
            "ecdsa/src/api.rs:other".into(),
        ]);
        let shared = check(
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
        let signature = check(&names, "formal/LeanCrypto/Signature.lean\0", true);
        assert_eq!((signature.all.covered, signature.all.pending), (1, 2));
        for path in [
            "scripts/dsa_ml_wrapper.py",
            "scripts/dsa_slh_wrapper.py",
            "scripts/check_lean_library.py",
        ] {
            let dsa = check(&names, path, true);
            assert_eq!((dsa.all.covered, dsa.all.pending), (2, 1));
            assert_eq!(dsa.groups[&Group::Dsa], Status::Pending);
        }
        for path in ["Cargo.lock", "formal/LeanCrypto/Bytes.lean"] {
            let all = check(&names, path, true);
            assert_eq!((all.all.covered, all.all.pending, all.all.review), (0, 3, 0));
        }
        for (gate, review) in [
            (".github/workflows/formal.yml", 3),
            (".github/workflows/sphincs-source.yml", 2),
            ("formal/Dsa/Native/required/traits.txt", 1),
            ("formal/V160/Audit.lean", 1),
            (BETA_AUDIT, 0),
        ] {
            let gated = check(&names, gate, true);
            assert_eq!((gated.all.covered, gated.all.review), (3 - review, review));
        }
        let changed = "crates/sphincs/src/v160/mod.rs\0crates/ml-dsa/README.md\0";
        let legacy = check(&names, changed, true);
        assert_eq!(
            (legacy.all.covered, legacy.all.total, legacy.all.pending),
            (2, 4, 1)
        );
        assert_eq!(legacy.crates["ecdsa"].covered, 0);
        assert_eq!((legacy.beta, legacy.v160), (1, 0));

        // The old certificate for encode must contribute neither coverage nor a pending check.
        names.insert("sphincs/src/hash.rs:encode".into());
        let vm = check(
            &names,
            "crates/aggregation/src/prover.rs\0crates/verifier/reference.json\0formal/Verifier/Axioms.lean\0",
            false,
        );
        assert_eq!((vm.beta, vm.v160, vm.all.pending), (0, 2, 0));
        for diff in [changed, "crates/sphincs/src/lib.rs\0"] {
            let current = check(&names, diff, false);
            assert_eq!((current.all.covered, current.all.pending), (1, 2));
        }
    }
}
