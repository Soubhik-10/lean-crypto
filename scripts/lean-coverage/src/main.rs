mod inventory;

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::LazyLock;

const CONTRACTS: &str = concat!(
    include_str!("../beta.txt"),
    "\n",
    include_str!("../v160.txt"),
    "\n",
    include_str!("../dsa.txt")
);
// A review pins the gate definitions. It is not proof of execution.
const REVIEWED: &str = "79003880920df7021ce2f2d6ec6bee70e04fc140";
const ARCHIVED: &str = "9a020e691541070ba1b95d608400901a8c94a6a6";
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
    fn reviewed(self) -> &'static str {
        match self {
            Self::Beta => ARCHIVED,
            Self::V160 | Self::Dsa => REVIEWED,
        }
    }

    fn audits(self) -> &'static [&'static str] {
        match self {
            Self::Beta => &[BETA_AUDIT],
            Self::V160 => &[
                "formal/V160/Audit.lean",
                "formal/V160/FacadeAudit.lean",
                "formal/V160/X86Audit.lean",
            ],
            Self::Dsa => &["formal/Dsa/Audit.lean", "formal/Dsa/Native/Audit.lean"],
        }
    }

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

fn gate(group: Group, path: &str) -> bool {
    group.audits().contains(&path)
        || match path {
            ".github/workflows/formal.yml" | "formal/LeanCrypto/Audit.lean" => true,
            ".github/workflows/sphincs-source.yml" => matches!(group, Group::Beta | Group::V160),
            "scripts/check_sphincs_v160.py"
            | "formal/V160/check_facade.py"
            | "formal/V160/check_search.py" => group == Group::V160,
            "scripts/check_dsa.py" | "scripts/dsa_mir.py" | "scripts/dsa_native_mir.py" => {
                group == Group::Dsa
            }
            _ => group == Group::Dsa && path.starts_with("formal/Dsa/Native/required"),
        }
}

fn git_output(args: &[&str]) -> std::process::Output {
    Command::new("git")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args(args)
        .output()
        .expect("run git")
}

fn git(args: &[&str]) -> String {
    let output = git_output(args);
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

// Only the workflow's successful scheduled main run can advance live groups.
// The archived job checks out a fixed source tree, never the scheduled head.
fn evidence(sha: &str) -> BTreeMap<Group, &str> {
    let mut runs = BTreeMap::from([(Group::Beta, ARCHIVED)]);
    if sha.len() != 40 || !sha.bytes().all(|b| b.is_ascii_hexdigit()) {
        return runs;
    }
    let mut changes = BTreeMap::new();
    for group in GROUPS {
        if group == Group::Beta {
            continue;
        }
        let reviewed = group.reviewed();
        let changed = changes.entry(reviewed).or_insert_with(|| {
            git_output(&["merge-base", "--is-ancestor", reviewed, sha])
                .status
                .success()
                .then(|| diff(reviewed, sha))
        });
        if let Some(paths) = changed
            && status(group, paths) != Status::Review
        {
            runs.insert(group, sha);
        }
    }
    runs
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

// Read the reviewed lists once, never code supplied by a PR. Gate comparisons
// ensure that the run and the reported revision still use these same lists.
static REQUIRED: LazyLock<BTreeMap<Group, Names>> = LazyLock::new(|| {
    GROUPS
        .into_iter()
        .map(|group| (group, required(group)))
        .collect()
});

fn required(group: Group) -> Names {
    let read = |file: &str| git(&["show", &format!("{}:{file}", group.reviewed())]);
    let mut names = Names::new();
    for file in group.audits() {
        let audit = read(file);
        let list = if group == Group::Dsa || group == Group::Beta {
            // These audits append conditional lists before calling LeanCrypto.audit.
            audit.split("LeanCrypto.audit").next().unwrap()
        } else {
            let (_, rest) = audit
                .split_once("let required : List Name := [")
                .or_else(|| audit.split_once("] ["))
                .expect("required theorem list");
            rest.split_once(']').unwrap().0
        };
        names.extend(list.split('`').skip(1).map(|part| {
            part.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.')
                .next()
                .unwrap()
                .to_string()
        }));
        // DSA builds these names dynamically. Restrict expansion to the
        // selected representatives actually used by the shared templates.
        if *file == "formal/Dsa/Audit.lean"
            && audit.contains("Name.str (Name.str `Dsa v) thm")
            && audit.contains("\"traits\"")
            && read("scripts/dsa_mir.py").contains("(\"MlDsa44\", True)")
        {
            names.insert("Dsa.MlDsa44.traits".into());
        }
        if *file == "formal/Dsa/Native/Audit.lean"
            && !git(&[
                "ls-tree",
                group.reviewed(),
                "--",
                "formal/Dsa/Native/required/SlhDsaShake128s",
            ])
            .is_empty()
        {
            for name in ["core", "source", "prepared", "buffers"] {
                if audit.contains(&format!("Name.str (Name.str `Dsa.Native v) \"{name}\"")) {
                    names.insert(format!("Dsa.Native.SlhDsaShake128s.{name}"));
                }
            }
        }
    }
    names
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
    let crate_input = |name: &str| {
        path.strip_prefix("crates/")
            .and_then(|p| p.strip_prefix(name))
            .is_some_and(|p| p.starts_with("/src/") || matches!(p, "/Cargo.toml" | "/build.rs"))
    };
    match group {
        Group::Dsa => {
            ["crypto", "ml-dsa", "slh-dsa", "keccak-lanes"]
                .into_iter()
                .any(crate_input)
                || path.starts_with("formal/Dsa/")
                || path.starts_with("formal/LeanCrypto/")
                || path == "scripts/check_lean_library.py"
                || (path.starts_with("scripts/dsa_") && path.ends_with(".py"))
        }
        Group::V160 => {
            crate_input("sphincs")
                || path.starts_with("crates/sphincs/tests/vectors/v160/")
                || path.starts_with("formal/V160/")
                || path.starts_with("formal/RustCrypto/")
                || path.starts_with("formal/Runtime/")
                || matches!(
                    path,
                    "crates/crypto/Cargo.toml"
                        | "crates/crypto/src/lib.rs"
                        | "crates/crypto/src/traits.rs"
                        | "crates/crypto/src/sphincs.rs"
                        | "formal/Adapters/V160.lean"
                        | "formal/LeanCrypto/Bytes.lean"
                        | "formal/LeanCrypto/BigEndian.lean"
                        | "formal/LeanCrypto/Merkle.lean"
                        | "formal/LeanCrypto/Signature.lean"
                        | "formal/Batching/Keccak.lean"
                        | "formal/ethlib.json"
                        | "formal/extractor.json"
                        | "scripts/extract_sphincs.py"
                        | "scripts/translate_sphincs.py"
                        | "scripts/sphincs_parallel.py"
                        | "scripts/prepare_batching.py"
                        | "scripts/prepare_rust_runtime.py"
                        | "scripts/test_translation.py"
                )
        }
        Group::Beta => {
            (crate_input("sphincs") && !path.starts_with("crates/sphincs/src/v160/"))
                || path.starts_with("formal/RustCrypto/")
                || path.starts_with("formal/Runtime/")
                || path.starts_with("formal/Batching/")
                || path.starts_with("formal/LeanCrypto/")
                || matches!(
                    path,
                    "formal/upstream.json" | "formal/extractor.json" | "formal/ethlib.json"
                )
                || (path.starts_with("scripts/")
                    && (path.contains("sphincs") || path.starts_with("scripts/prepare_")))
        }
    }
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
        if gate(group, path) {
            return Status::Review;
        }
        if affected(group, path) {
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
        if !names.contains(&id) || !REQUIRED[&group].contains(theorem) {
            continue;
        }
        let state = *report.groups.entry(group).or_insert_with(|| check(group));
        claims
            .entry(id)
            .and_modify(|s| *s = (*s).max(state))
            .or_insert(state);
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
        let run = evidence.get(&group);
        let sha = run.copied().unwrap_or_else(|| group.reviewed());
        let changed = diffs.entry(sha).or_insert_with(|| diff(sha, rev));
        match status(group, changed) {
            Status::Covered if run.is_none() => Status::Pending,
            state => state,
        }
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
    println!("| Proof group | Reviewed gates | Evidence revision | Status |");
    println!("| :--- | :--- | :--- | :--- |");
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
        let run = evidence
            .get(group)
            .map_or_else(|| "—".to_string(), |sha| format!("`{sha:.8}`"));
        println!("| {name} | `{:.8}` | {run} | {label} |", group.reviewed());
    }
    println!();
    if nightly.len() == 40 && nightly.bytes().all(|b| b.is_ascii_hexdigit()) {
        println!("The supplied scheduled main run used `{nightly:.8}`.\n");
    }
    println!(
        "One source-linked property on one target suffices. Shared definitions count once. \
        The 160-v1 map distinguishes scalar AArch64, conditional parallel and x86 search results. \
        DSA includes selected MIR and source checks. Models and tests alone are excluded."
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reviewed_bindings_exist_in_rust_and_their_own_required_audits() {
        let mut cache = Cache::new();
        let mut inventories = BTreeMap::new();
        let mut seen = BTreeSet::new();
        for (path, name, theorem) in contracts() {
            let group = Group::of(theorem);
            let names = inventories
                .entry(group.reviewed())
                .or_insert_with(|| definitions(group.reviewed(), &mut cache));
            let id = format!("{path}:{name}");
            assert!(names.contains(&id), "{id}");
            assert!(REQUIRED[&group].contains(theorem), "{theorem}");
            assert!(seen.insert((id, group)), "{path}:{name}");
            assert!(affected(group, &format!("crates/{path}")), "{path}");
        }
        assert!(!REQUIRED[&Group::Dsa].contains("Dsa.Native.SlhDsaShake192s.core"));
        assert!(!REQUIRED[&Group::Dsa].contains("Dsa.Native.MlDsa44.buffers"));
        let names = &inventories[REVIEWED];
        assert!(names.contains("sphincs/src/v160/mod.rs:verify"));
        assert!(!names.contains("sphincs/src/lib.rs:verify"));
        assert!(!names.contains("sphincs/src/params.rs:digest_index"));
        assert!(names.contains("sphincs/src/v160/params.rs:digest_index"));
        assert!(
            !names
                .iter()
                .any(|id| id.starts_with("aggregation/") || id.starts_with("verifier/"))
        );
    }

    #[test]
    fn migration_needs_a_matching_run_even_after_review() {
        let old_run = "f751beeff890e55645951216a1cd095275e35cc3";
        let mut cache = Cache::new();
        let stale = evidence(old_run);
        assert_eq!(stale, evidence(""));
        assert_eq!(stale, evidence(&"0".repeat(40)));
        let before = compare(REVIEWED, &stale, &mut cache);
        assert_eq!(before.all.total, 342);
        assert_eq!((before.all.covered, before.all.review), (0, 0));
        assert!(!before.groups.contains_key(&Group::Beta));
        assert!(before.groups.values().all(|s| *s == Status::Pending));

        // Simulate the next successful run with these exact gates and inputs.
        let current = evidence(REVIEWED);
        let after = compare(REVIEWED, &current, &mut cache);
        assert_eq!(after.all.covered, before.all.pending);
        assert_eq!((after.all.review, after.all.pending), (0, 0));
        for (krate, count) in [
            ("crypto", 12),
            ("ml-dsa", 29),
            ("slh-dsa", 46),
            ("sphincs", 60),
        ] {
            assert_eq!(after.crates[krate].covered, count, "{krate}");
        }
        // The older tree still has different workflow gates.
        let legacy = compare(old_run, &current, &mut cache);
        assert_eq!(legacy.groups[&Group::V160], Status::Review);
        assert_eq!(legacy.groups[&Group::Dsa], Status::Review);
    }

    #[test]
    fn shared_definitions_count_once_and_changed_gates_stay_under_review() {
        let names = Names::from([
            "sphincs/src/signature.rs:take".into(),
            "sphincs/src/signing.rs:sign#2".into(),
            "sphincs/src/wots/core.rs:recover_chains#2".into(),
            "ml-dsa/src/native/polynomial.rs:center".into(),
            "sphincs/src/removed.rs:take".into(),
        ]);
        let check = |changed: &str, beta| report(&names, beta, |g| status(g, changed));
        assert_eq!(check("", true).all.covered, 4);
        assert_eq!(check("formal/V160/Audit.lean", true).all.covered, 4);
        assert_eq!(check("", false).all.covered, 3);
        for path in [
            "formal/V160/Audit.lean",
            "formal/V160/FacadeAudit.lean",
            "formal/V160/X86Audit.lean",
            ".github/workflows/sphincs-source.yml",
        ] {
            let result = check(path, false);
            assert_eq!((result.all.covered, result.all.review), (1, 2));
        }
        for path in [
            "formal/Dsa/Native/required/SlhDsaShake128s",
            "formal/Dsa/Audit.lean",
            "scripts/dsa_mir.py",
        ] {
            let result = check(path, false);
            assert_eq!((result.all.covered, result.all.review), (2, 1));
        }
        assert_eq!(check(".github/workflows/formal.yml", false).all.review, 3);
        assert_eq!(check("formal/LeanCrypto/Audit.lean", false).all.review, 3);
        assert_eq!(check("Cargo.lock", false).all.pending, 3);
        assert_eq!(check("scripts/dsa_slh_wrapper.py", false).all.pending, 1);
        assert_eq!(check("crates/crypto/src/sphincs.rs", false).all.pending, 3);
        let mixed = check("formal/V160/Audit.lean\0crates/ml-dsa/src/lib.rs\0", false);
        assert_eq!((mixed.all.review, mixed.all.pending), (2, 1));
        assert_eq!(check("formal/Verifier/Axioms.lean", false).all.covered, 3);
    }
}
