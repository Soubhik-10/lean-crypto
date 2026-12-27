mod inventory;

use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;

const CONTRACTS: &str = concat!(
    include_str!("../beta.txt"),
    "\n",
    include_str!("../v160.txt"),
    "\n",
    include_str!("../dsa.txt"),
    "\n",
    include_str!("../ecdsa.txt"),
    "\n",
    include_str!("../hashes.txt")
);
// Only the supplemental hand-reviewed links are tied to this Rust snapshot.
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
    Ecdsa,
    Facade,
    NativeSha2,
    KeccakStream,
    FastKeccak,
    SharedShake,
    Cleanup,
}

impl Group {
    #[cfg(test)]
    fn reviewed(self) -> &'static str {
        match self {
            Self::Beta => ARCHIVED,
            _ => REVIEWED,
        }
    }

    fn audits(self) -> &'static [&'static str] {
        match self {
            Self::Beta => &[BETA_AUDIT],
            Self::V160 => &[
                "formal/V160/Audit.lean",
                "formal/V160/FacadeAudit.lean",
                "formal/V160/X86Audit.lean",
                "formal/V160/X86SourceAudit.lean",
                "formal/V160/ProductionAudit.lean",
            ],
            Self::Dsa => &["formal/Dsa/Audit.lean", "formal/Dsa/Native/Audit.lean"],
            Self::Ecdsa => &["formal/Ecdsa/Audit.lean"],
            Self::Facade => &["formal/Facade/Audit.lean"],
            Self::NativeSha2 => &["formal/NativeSha2/Audit.lean"],
            Self::KeccakStream => &["formal/KeccakStream/Audit.lean"],
            Self::FastKeccak => &["formal/FastKeccak/Audit.lean"],
            Self::SharedShake => &["formal/SharedShake/Audit.lean"],
            Self::Cleanup => &["formal/CleanupAudit.lean"],
        }
    }

    fn of(theorem: &str) -> Option<Self> {
        Some(match theorem.split_once('.')?.0 {
            "RustCrypto" | "RustIndex" | "RustParser" => Self::Beta,
            "V160" => Self::V160,
            "Dsa" => Self::Dsa,
            "Ecdsa" => Self::Ecdsa,
            "Facade" => Self::Facade,
            "NativeSha2" => Self::NativeSha2,
            "KeccakStream" => Self::KeccakStream,
            "FastKeccak" => Self::FastKeccak,
            "SharedShake" => Self::SharedShake,
            "Cleanup" => Self::Cleanup,
            _ => return None,
        })
    }

    fn job(self) -> &'static str {
        match self {
            Self::V160 => "v160",
            Self::Ecdsa | Self::Facade | Self::Dsa => "dsa",
            Self::Beta => "archive",
            _ => "library",
        }
    }

    // Only modules where the checker identifies Rust bodies can earn credit.
    // The broader dependency graph in affected() only invalidates evidence.
    fn owns(self, path: &str) -> bool {
        match self {
            Self::Beta => false,
            Self::V160 => matches!(
                path,
                "sphincs/src/signing.rs"
                    | "sphincs/src/hash.rs"
                    | "sphincs/src/fors.rs"
                    | "sphincs/src/wots/core.rs"
            ),
            Self::Dsa => matches!(
                path,
                "ml-dsa/src/native/algorithm.rs"
                    | "ml-dsa/src/native/polynomial.rs"
                    | "ml-dsa/src/native/matrix_batch.rs"
                    | "slh-dsa/src/algorithm/hash.rs"
                    | "slh-dsa/src/algorithm/wots.rs"
                    | "slh-dsa/src/algorithm/fors.rs"
            ),
            Self::Ecdsa => matches!(
                path,
                "ecdsa/src/api.rs" | "ecdsa/src/point.rs" | "ecdsa/src/arithmetic.rs"
            ),
            Self::Facade => path == "crypto/src/ecdsa.rs",
            Self::NativeSha2 => path == "ecdsa/src/sha2.rs",
            Self::KeccakStream => matches!(
                path,
                "keccak/src/lib.rs" | "keccak/src/asm.rs" | "keccak/src/scalar.rs"
            ),
            Self::FastKeccak => matches!(
                path,
                "keccak/src/lib.rs"
                    | "keccak-lanes/src/lib.rs"
                    | "sphincs/src/hash/dispatch.rs"
                    | "sphincs/src/hash/avx512.rs"
                    | "sphincs/src/hash/fast_batch.rs"
            ),
            Self::SharedShake => matches!(
                path,
                "shake/src/lib.rs"
                    | "shake/src/scalar.rs"
                    | "keccak-lanes/src/lib.rs"
                    | "ml-dsa/src/native/algorithm.rs"
                    | "ml-dsa/src/native/polynomial.rs"
                    | "slh-dsa/src/algorithm/hash.rs"
                    | "sphincs/src/hash.rs"
                    | "sphincs/src/wots/core.rs"
            ),
            Self::Cleanup => matches!(
                path.split_once("/src/"),
                Some(("shake" | "ecdsa" | "ml-dsa" | "slh-dsa" | "sphincs", _))
            ),
        }
    }
}

fn gate(group: Group, path: &str) -> bool {
    group.audits().contains(&path)
        || match path {
            ".github/workflows/formal.yml"
            | "formal/LeanCrypto/Audit.lean"
            | "scripts/lean-coverage/collect.sh" => true,
            ".github/workflows/sphincs-source.yml" => matches!(group, Group::Beta | Group::V160),
            "scripts/check_sphincs_v160.py"
            | "formal/V160/check_x86.py"
            | "formal/V160/check_production.py"
            | "formal/V160/check_facade.py"
            | "formal/V160/check_search.py" => group == Group::V160,
            "scripts/check_dsa.py" | "scripts/dsa_mir.py" | "scripts/dsa_native_mir.py" => {
                group == Group::Dsa
            }
            "scripts/check_ecdsa.py" => group == Group::Ecdsa,
            "scripts/check_ecdsa_facade.py" => group == Group::Facade,
            "scripts/check_native_sha2.py" => group == Group::NativeSha2,
            "scripts/check_keccak_stream.py" => group == Group::KeccakStream,
            "scripts/check_fast_keccak.py" => group == Group::FastKeccak,
            "scripts/check_shake.py" | "scripts/keccak_lanes.py" => group == Group::SharedShake,
            "scripts/check_cleanup.py" => group == Group::Cleanup,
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

#[derive(Default)]
struct Evidence<'a> {
    sha: &'a str,
    required: BTreeMap<Group, Names>,
    bindings: BTreeSet<(Group, String, String)>,
    changed_sources: Names,
}

impl<'a> Evidence<'a> {
    fn read(sha: &'a str, receipts: &str) -> Self {
        if receipts.is_empty()
            || sha.len() != 40
            || !sha.bytes().all(|b| b.is_ascii_hexdigit())
            || !git_output(&["merge-base", "--is-ancestor", REVIEWED, sha])
                .status
                .success()
        {
            return Self::default();
        }
        let mut proof = Self {
            sha,
            ..Self::default()
        };
        for path in diff(REVIEWED, sha).split_terminator('\0') {
            if let Some(path) = path.strip_prefix("crates/") {
                proof.changed_sources.insert(path.into());
            }
        }
        // Only a trusted scheduled run supplies these rows. Never interpret
        // arbitrary theorem names as Rust identifiers or infer from file pins.
        for line in receipts.lines() {
            let fields: Vec<_> = line.split('\t').collect();
            let Some(group) = fields.last().and_then(|name| Group::of(name)) else {
                continue;
            };
            if group == Group::Beta || fields[0] != group.job() {
                continue;
            }
            match fields.as_slice() {
                [_, theorem] => {
                    proof
                        .required
                        .entry(group)
                        .or_default()
                        .insert((*theorem).into());
                }
                [_, owner, path, name, theorem]
                    if *owner == format!("{group:?}") && group.owns(path) =>
                {
                    proof
                        .bindings
                        .insert((group, format!("{path}:{name}"), (*theorem).into()));
                }
                _ => {}
            }
        }
        proof
    }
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

// Check historical map integrity in tests only. A source file containing
// a theorem name is never used as execution evidence.
#[cfg(test)]
fn required(group: Group) -> Names {
    let read = |file: &str| git(&["show", &format!("{}:{file}", group.reviewed())]);
    let mut names = Names::new();
    for file in group.audits() {
        if matches!(
            *file,
            "formal/V160/X86SourceAudit.lean" | "formal/V160/ProductionAudit.lean"
        ) {
            continue;
        }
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
    if path == "scripts/check_lean_library.py" {
        return group != Group::Beta;
    }
    let bytes = path == "formal/LeanCrypto/Bytes.lean";
    let codecs = bytes || path == "formal/LeanCrypto/BigEndian.lean";
    let permutation = matches!(
        path,
        "formal/ethlib.json" | "scripts/prepare_batching.py" | "formal/Batching/Keccak.lean"
    );
    let batching = permutation
        || matches!(
            path,
            "formal/Batching/Bytes.lean" | "formal/Batching/Constants.lean"
        );
    match group {
        Group::Cleanup => {
            ["shake", "ml-dsa", "slh-dsa", "ecdsa", "sphincs"]
                .into_iter()
                .any(crate_input)
                || path.starts_with("scripts/cleanup_")
                || matches!(
                    path,
                    "formal/Cleanup.lean"
                        | "scripts/dsa_native_mir.py"
                        | "scripts/dsa_slh_wrapper.py"
                        | "scripts/sphincs_parallel.py"
                )
        }
        Group::Ecdsa => {
            codecs
                || matches!(
                    path,
                    "formal/Adapters/Sha2.lean" | "formal/Adapters/Sha2Compression.lean"
                )
                || path.starts_with("scripts/ecdsa_")
                || path.starts_with("formal/Ecdsa/")
                || (crate_input("ecdsa") && path != "crates/ecdsa/src/sha2.rs")
        }
        Group::Facade => {
            affected(Group::Ecdsa, path)
                || path == "scripts/check_ecdsa.py"
                || path.starts_with("formal/Facade/")
                || crate_input("ecdsa")
                || matches!(
                    path,
                    "crates/crypto/Cargo.toml"
                        | "crates/crypto/src/lib.rs"
                        | "crates/crypto/src/traits.rs"
                        | "crates/crypto/src/ecdsa.rs"
                )
        }
        Group::NativeSha2 => {
            codecs
                || path.starts_with("formal/NativeSha2/")
                || matches!(
                    path,
                    "formal/Adapters/Sha2.lean"
                        | "formal/Adapters/Sha2Compression.lean"
                        | "crates/ecdsa/Cargo.toml"
                        | "crates/ecdsa/src/sha2.rs"
                        | "crates/ecdsa/src/api.rs"
                        | "crates/ecdsa/src/lib.rs"
                        | "crates/ecdsa/src/p384.rs"
                        | "crates/ecdsa/src/p521.rs"
                )
        }
        Group::KeccakStream => {
            batching
                || path.starts_with("formal/KeccakStream/")
                || matches!(
                    path,
                    "crates/keccak/Cargo.toml"
                        | "crates/keccak/src/lib.rs"
                        | "crates/keccak/src/asm.rs"
                        | "crates/keccak/src/scalar.rs"
                )
        }
        Group::FastKeccak => {
            batching
                || path.starts_with("formal/FastKeccak/")
                || crate_input("keccak-lanes")
                || path.starts_with("crates/sphincs/src/hash/")
                || matches!(
                    path,
                    "crates/keccak/Cargo.toml"
                        | "crates/keccak/src/lib.rs"
                        | "crates/keccak/src/batch.rs"
                        | "crates/sphincs/Cargo.toml"
                        | "crates/sphincs/src/hash.rs"
                        | "crates/sphincs/src/v160/params.rs"
                )
        }
        Group::SharedShake => {
            bytes
                || permutation
                || path == "formal/Batching/Constants.lean"
                || path.starts_with("formal/SharedShake/")
                || ["shake", "keccak-lanes", "ml-dsa", "slh-dsa", "sphincs"]
                    .into_iter()
                    .any(crate_input)
                || matches!(
                    path,
                    "formal/LeanCrypto/Hash.lean"
                        | "formal/LeanCrypto/Shake.lean"
                        | "scripts/dsa_native_mir.py"
                )
        }
        Group::Dsa => {
            ["crypto", "ml-dsa", "slh-dsa", "keccak-lanes"]
                .into_iter()
                .any(crate_input)
                || path.starts_with("formal/Dsa/")
                || path.starts_with("formal/LeanCrypto/")
                || (path.starts_with("scripts/dsa_") && path.ends_with(".py"))
        }
        Group::V160 => {
            crate_input("sphincs")
                || crate_input("shake")
                || codecs
                || batching
                || crate_input("keccak-lanes")
                || matches!(
                    path,
                    "crates/keccak/src/lib.rs"
                        | "crates/keccak/src/batch.rs"
                        | "formal/FastKeccak/Contracts.lean"
                        | "formal/FastKeccak/Access.lean"
                        | "formal/FastKeccak/Dispatch.lean"
                        | "scripts/check_fast_keccak.py"
                )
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
                        | "formal/Dsa/Native/SlhTree.lean"
                        | "formal/LeanCrypto/Hash.lean"
                        | "formal/LeanCrypto/Shake.lean"
                        | "formal/SharedShake/Contracts.lean"
                        | "formal/SharedShake/Optimized.lean"
                        | "scripts/check_shake.py"
                        | "scripts/keccak_lanes.py"
                        | "scripts/dsa_native_mir.py"
                        | "formal/LeanCrypto/Merkle.lean"
                        | "formal/LeanCrypto/Signature.lean"
                        | "formal/extractor.json"
                        | "scripts/extract_sphincs.py"
                        | "scripts/translate_sphincs.py"
                        | "scripts/sphincs_parallel.py"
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
    Unknown,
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
    unknown: usize,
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
        self.unknown += usize::from(status == Some(Status::Unknown));
        self.pending += usize::from(status == Some(Status::Pending));
        self.review += usize::from(status == Some(Status::Review));
    }
}

#[derive(Default)]
struct Report {
    scope: Names,
    all: Coverage,
    crates: BTreeMap<String, Coverage>,
    groups: BTreeMap<Group, Status>,
    automatic: Names,
    cleanup: Names,
    unmapped: BTreeMap<String, Vec<String>>,
}

const FUNCTIONAL: [Group; 8] = [
    Group::V160,
    Group::Dsa,
    Group::Ecdsa,
    Group::Facade,
    Group::NativeSha2,
    Group::KeccakStream,
    Group::FastKeccak,
    Group::SharedShake,
];

fn report(
    names: &Names,
    beta: bool,
    proof: &Evidence,
    mut check: impl FnMut(Group) -> Status,
) -> Report {
    let mut report = Report::default();
    let mut claims = BTreeMap::<String, Status>::new();
    let mut record = |group, id: &str, theorem: &str, automatic: bool| {
        if !names.contains(id) || (group == Group::Beta && !beta) {
            return;
        }
        let state = *report.groups.entry(group).or_insert_with(|| check(group));
        let state = if group == Group::Beta {
            state
        } else if let Some(required) = proof.required.get(&group) {
            if !required.contains(theorem)
                || (!automatic
                    && proof
                        .changed_sources
                        .contains(id.rsplit_once(':').unwrap().0))
            {
                Status::Review
            } else {
                state
            }
        } else {
            Status::Pending
        };
        if group == Group::Cleanup {
            // A normal-return wipe does not establish functional correctness.
            if state == Status::Covered {
                report.cleanup.insert(id.into());
            }
            return;
        }
        if automatic && state == Status::Covered {
            report.automatic.insert(id.into());
        }
        claims
            .entry(id.into())
            .and_modify(|s| *s = (*s).max(state))
            .or_insert(state);
    };
    for (group, id, theorem) in &proof.bindings {
        record(*group, id, theorem, true);
    }
    for (path, name, theorem) in contracts() {
        let group = Group::of(theorem).expect("known map namespace");
        record(group, &format!("{path}:{name}"), theorem, false);
    }
    for id in names {
        let krate = id.split_once('/').unwrap().0;
        let (file, name) = id.rsplit_once(':').unwrap();
        // An absent receipt can hide a binding emitted only by that checker.
        let state = claims.get(id).copied().or_else(|| {
            FUNCTIONAL
                .iter()
                .any(|g| !proof.required.contains_key(g) && g.owns(file))
                .then_some(Status::Unknown)
        });
        if state.is_none() {
            report
                .unmapped
                .entry(file.into())
                .or_default()
                .push(name.into());
        }
        report.all.count(state);
        report.crates.entry(krate.into()).or_default().count(state);
    }
    report
}

fn compare(rev: &str, proof: &Evidence, cache: &mut Cache) -> Report {
    let names = definitions(rev, cache);
    let beta = names.contains("sphincs/src/lib.rs:verify")
        && !git(&["ls-tree", rev, "--", BETA_AUDIT]).is_empty();
    let changed = (!proof.required.is_empty()).then(|| diff(proof.sha, rev));
    let mut result = report(&names, beta, proof, |group| {
        if group == Group::Beta {
            return status(group, &diff(ARCHIVED, rev));
        }
        if !proof.required.contains_key(&group) {
            return Status::Pending;
        }
        // Changed inputs can be checked by the next scheduled run. Only a
        // missing witness or a stale manual source link needs human review.
        match status(group, changed.as_deref().unwrap()) {
            Status::Covered => Status::Covered,
            _ => Status::Pending,
        }
    });
    result.scope = names;
    result
}

fn unmapped_files(report: &Report) -> String {
    let mut files = String::new();
    for (path, names) in &report.unmapped {
        // PR filenames are untrusted. Keep them in a single code span and
        // leave space for the summary within the GitHub comment limit.
        let file = path.escape_default().to_string().replace('`', "%60");
        let line = format!("- `crates/{file}` — `{}`\n", names.join("`, `"));
        if files.len() + line.len() > 40_000 {
            files.push_str("Additional files omitted to fit the comment limit.\n");
            break;
        }
        files.push_str(&line);
    }
    files
}

fn inventory_change(base: &Report, head: &Report, changed: &str) -> String {
    let files: BTreeSet<_> = base
        .scope
        .union(&head.scope)
        .map(|id| id.rsplit_once(':').unwrap().0)
        .collect();
    let touched = changed
        .split_terminator('\0')
        .filter_map(|path| path.strip_prefix("crates/"))
        .filter(|path| files.contains(path))
        .count();
    format!(
        "Rust definitions in scope — {} at the merge base, {} at the PR head. \
         {} added, {} removed, {touched} source files changed.",
        base.scope.len(),
        head.scope.len(),
        head.scope.difference(&base.scope).count(),
        base.scope.difference(&head.scope).count()
    )
}

fn main() {
    let mut args = std::env::args().skip(1);
    let nightly = std::env::var("PROOF_SHA").unwrap_or_default();
    let receipts = std::env::var_os("PROOF_RECEIPTS")
        .map(|path| std::fs::read_to_string(path).expect("read scheduled coverage receipts"))
        .unwrap_or_default();
    let evidence = Evidence::read(&nightly, &receipts);
    let mut cache = Cache::new();
    let merge = args.next().expect("merge base");
    let revision = args.next().expect("PR head");
    let base = compare(&merge, &evidence, &mut cache);
    let head = compare(&revision, &evidence, &mut cache);
    let (before, now) = (&base.all, &head.all);
    println!(
        "{}\n",
        inventory_change(&base, &head, &diff(&merge, &revision))
    );
    if evidence.required.is_empty() && !head.groups.contains_key(&Group::Beta) {
        println!("**Coverage unavailable.** No matching scheduled proof receipts.");
        return;
    }
    if FUNCTIONAL
        .iter()
        .any(|g| !evidence.required.contains_key(g))
        || before.pending + now.pending > 0
    {
        println!(
            "**Incomplete evidence.** Confirmed {} definitions at the PR head and {} at the merge base. \
             Missing receipts or changed inputs prevent a complete comparison.\n",
            now.covered, before.covered
        );
    } else if now.total > 0 && before.total > 0 {
        println!(
            "**{} of {} definitions ({:.1}%)** have current functional evidence. The merge base had {} of {} ({:.1}%).\n",
            now.covered,
            now.total,
            now.percent(),
            before.covered,
            before.total,
            before.percent()
        );
    }
    println!(
        "Checkers identified {} definitions directly. Reviewed links add {} more with audited witnesses.",
        head.automatic.len(),
        now.covered - head.automatic.len()
    );
    if evidence.required.contains_key(&Group::Cleanup) {
        println!(
            "Cleanup evidence covers {} definitions separately.\n",
            head.cleanup.len()
        );
    } else {
        println!("Cleanup evidence is unavailable.\n");
    }
    println!(
        "| Crate | Confirmed / total | No link | Mapping unknown | Awaiting nightly | Review link |"
    );
    println!("| :--- | ---: | ---: | ---: | ---: | ---: |");
    let mut remaining = 12_000;
    for (krate, c) in &head.crates {
        let row = format!(
            "| `lean-{krate}` | {} / {} | {} | {} | {} | {} |",
            c.covered,
            c.total,
            c.total - c.covered - c.pending - c.review - c.unknown,
            c.unknown,
            c.pending,
            c.review
        );
        if row.len() + 1 > remaining {
            println!("\nAdditional crates omitted to fit the comment limit.");
            break;
        }
        remaining -= row.len() + 1;
        println!("{row}");
    }
    println!();
    println!("| Proof group | Required theorems checked | Evidence |");
    println!("| :--- | ---: | :--- |");
    for (group, state) in &head.groups {
        let name = match group {
            Group::Beta => "leanSPHINCS beta.3",
            Group::V160 => "leanSPHINCS 160-v1",
            Group::Dsa => "DSA",
            Group::Ecdsa => "ECDSA P-384 / P-521",
            Group::Facade => "ECDSA facade",
            Group::NativeSha2 => "Native SHA-384 / SHA-512",
            Group::KeccakStream => "Keccak stream and assembly wrapper",
            Group::FastKeccak => "Batched Keccak and dispatch",
            Group::SharedShake => "Shared SHAKE128 / SHAKE256",
            Group::Cleanup => "Cleanup (separate)",
        };
        let required = evidence.required.get(group);
        let label = match state {
            Status::Covered => "Inputs match",
            Status::Unknown => "Mapping unavailable",
            Status::Pending if required.is_none() => "No successful job receipt",
            Status::Pending => "Inputs changed since nightly",
            Status::Review => "Archived gate changed",
        };
        let count = required.map_or_else(|| "—".to_string(), |names| names.len().to_string());
        println!("| {name} | {count} | {label} |");
    }
    println!();
    println!(
        "One source-linked property on one target suffices. Shared definitions count once. \
        The 160-v1 results include scalar AArch64, conditional parallel and selected x86 schedules. \
        DSA includes selected MIR and source checks. ECDSA facade contracts cover delegation. \
        Native SHA-2 and shared SHAKE require their respective features. Keccak wrapper results \
        assume the assembly contract or CPU probe where applicable. Models and tests alone are excluded."
    );
    if !head.unmapped.is_empty() {
        println!("\n<details>\n<summary>Unmapped definitions by source file</summary>\n");
        println!("{}\n</details>", unmapped_files(&head));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::LazyLock;

    static REQUIRED: LazyLock<BTreeMap<Group, Names>> = LazyLock::new(|| {
        let mut groups = BTreeMap::new();
        for (_, _, theorem) in contracts() {
            let group = Group::of(theorem).unwrap();
            groups.entry(group).or_insert_with(|| required(group));
        }
        groups
    });

    fn simulated() -> Evidence<'static> {
        Evidence {
            sha: REVIEWED,
            required: REQUIRED.clone(),
            ..Evidence::default()
        }
    }

    #[test]
    fn reviewed_bindings_exist_in_rust_and_their_own_required_audits() {
        let mut cache = Cache::new();
        let mut inventories = BTreeMap::new();
        let mut seen = BTreeSet::new();
        for (path, name, theorem) in contracts() {
            let group = Group::of(theorem).unwrap();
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
        let stale = Evidence::read(old_run, "dsa\tDsa.MlDsa44.traits");
        assert!(stale.required.is_empty());
        assert!(Evidence::read(REVIEWED, "").required.is_empty());
        let before = compare(REVIEWED, &stale, &mut cache);
        assert_eq!(before.all.total, 342);
        assert_eq!((before.all.covered, before.all.review), (0, 0));
        assert!(!before.groups.contains_key(&Group::Beta));
        assert!(before.groups.values().all(|s| *s == Status::Pending));

        // Simulate the next successful run with these exact gates and inputs.
        let current = simulated();
        let after = compare(REVIEWED, &current, &mut cache);
        assert_eq!(after.all.covered, before.all.pending);
        assert_eq!((after.all.review, after.all.pending), (0, 0));
        for (krate, count) in [
            ("crypto", 17),
            ("ecdsa", 45),
            ("keccak", 9),
            ("keccak-lanes", 1),
            ("ml-dsa", 32),
            ("shake", 5),
            ("slh-dsa", 51),
            ("sphincs", 67),
        ] {
            assert_eq!(after.crates[krate].covered, count, "{krate}");
        }
        assert!(before.all.unknown > 0);
        assert_eq!(after.all.unknown, 0);
        assert_eq!(after.unmapped.values().map(Vec::len).sum::<usize>(), 115);
        // The older tree still has different workflow gates.
        let legacy = compare(old_run, &current, &mut cache);
        assert_eq!(legacy.groups[&Group::V160], Status::Pending);
        assert_eq!(legacy.groups[&Group::Dsa], Status::Pending);
    }

    #[test]
    fn new_audited_bodies_require_the_right_job_and_witness() {
        let sha = "aaf3b17153c2595f9ed7a93d69a96f6d7d9c0cd3";
        let rows = "v160\tV160.X86.recover_window\n\
                    v160\tV160\tsphincs/src/wots/core.rs\trecover_window\tV160.X86.recover_window\n\
                    v160\tV160\tsphincs/src/wots/core.rs\trecover_group\tV160.X86.absent\n\
                    dsa\tV160\tsphincs/src/wots/core.rs\tread_window\tV160.X86.recover_window\n\
                    v160\tV160\tshake/src/lib.rs\tdrop\tV160.X86.recover_window\n\
                    library\tSharedShake.Consumers.wots_take\n\
                    library\tSharedShake\tsphincs/src/fors.rs\tsign_batch\tSharedShake.Consumers.wots_take\n\
                    library\tCleanup.shake\n\
                    library\tCleanup\tshake/src/lib.rs\tdrop\tCleanup.shake";
        let proof = Evidence::read(sha, rows);
        assert!(affected(Group::SharedShake, "crates/sphincs/src/fors.rs"));
        assert_eq!(proof.bindings.len(), 3);
        let mut cache = Cache::new();
        let head = compare(sha, &proof, &mut cache);
        assert_eq!(head.automatic.len(), 1);
        assert!(
            head.automatic
                .contains("sphincs/src/wots/core.rs:recover_window")
        );
        assert_eq!(head.all.covered, 1);
        assert!(head.cleanup.contains("shake/src/lib.rs:drop"));
        assert!(head.unmapped["shake/src/lib.rs"].contains(&"drop".into()));
        assert_eq!(compare(REVIEWED, &proof, &mut cache).all.covered, 0);
    }

    #[test]
    fn missing_receipts_hide_only_possible_automatic_links() {
        let names = Names::from([
            "shake/src/lib.rs:only_automatic".into(),
            "sphincs/src/wots/core.rs:only_automatic".into(),
            "example/src/lib.rs:never_claimed".into(),
        ]);
        let mut proof = simulated();
        proof.required.remove(&Group::V160);
        let partial = report(&names, false, &proof, |_| Status::Covered);
        assert_eq!(partial.all.unknown, 1);
        assert_eq!(partial.crates["sphincs"].unknown, 1);
        assert_eq!(partial.unmapped.len(), 2);
        let full = report(&names, false, &simulated(), |_| Status::Covered);
        assert_eq!(full.all.unknown, 0);
        assert_eq!(full.unmapped.len(), 3);
    }

    #[test]
    fn independent_audits_and_shared_inputs() {
        use Group::*;
        let names = Names::from([
            "ecdsa/src/api.rs:verify#2".into(), // ECDSA and native SHA-2
            "ecdsa/src/api.rs:verify_digest".into(),
            "crypto/src/ecdsa.rs:verify".into(),
            "keccak-lanes/src/lib.rs:round".into(),
            "keccak/src/asm.rs:hash".into(),
            "shake/src/lib.rs:read".into(),
            "sphincs/src/signing.rs:expand_key".into(), // 160-v1 and SHAKE
            "ml-dsa/src/native/polynomial.rs:center".into(),
            "keccak-lanes/src/lib.rs:rotate".into(),
        ]);
        let proof = simulated();
        let check = |changed| report(&names, false, &proof, |g| status(g, changed));
        let live = check("");
        assert_eq!((live.all.covered, live.all.total), (8, 9));
        assert_eq!(
            unmapped_files(&live),
            "- `crates/keccak-lanes/src/lib.rs` — `rotate`\n"
        );
        let lanes = check("crates/keccak-lanes/src/lib.rs");
        assert_eq!(lanes.groups[&FastKeccak], Status::Pending);
        assert_eq!(lanes.groups[&Dsa], Status::Pending);
        assert_eq!(lanes.groups[&SharedShake], Status::Pending);
        assert_eq!(lanes.groups[&V160], Status::Pending);
        assert_eq!(
            check("scripts/keccak_lanes.py").groups[&SharedShake],
            Status::Review
        );
        assert_eq!(lanes.all.pending, 4);
        let curve = check("crates/ecdsa/src/point.rs");
        assert_eq!(curve.groups[&Ecdsa], Status::Pending);
        assert_eq!(curve.groups[&SharedShake], Status::Covered);
        assert_eq!(curve.groups[&NativeSha2], Status::Covered);
        assert_eq!(curve.crates["ecdsa"].covered, 1);
        let shared = check("formal/Batching/Keccak.lean");
        for group in [FastKeccak, KeccakStream, SharedShake, V160] {
            assert_eq!(shared.groups[&group], Status::Pending);
        }
        for input in [
            "crates/shake/src/lib.rs",
            "crates/sphincs/src/hash.rs",
            "crates/sphincs/src/fors.rs",
            "crates/sphincs/src/wots/core.rs",
            "formal/SharedShake/Contracts.lean",
            "formal/SharedShake/Optimized.lean",
            "scripts/check_shake.py",
            "scripts/keccak_lanes.py",
            "scripts/dsa_native_mir.py",
        ] {
            let changed = check(input);
            assert_eq!(changed.groups[&V160], Status::Pending, "{input}");
            assert_ne!(changed.groups[&SharedShake], Status::Covered, "{input}");
        }
        for input in [
            "crates/ml-dsa/src/native/polynomial.rs",
            "crates/slh-dsa/src/algorithm/hash.rs",
        ] {
            let changed = check(input);
            assert_eq!(changed.groups[&V160], Status::Covered, "{input}");
            assert_eq!(changed.groups[&Dsa], Status::Pending, "{input}");
            assert_eq!(changed.groups[&SharedShake], Status::Pending, "{input}");
        }
        let dsa = check("formal/SharedShake/Dsa.lean");
        assert_eq!(dsa.groups[&V160], Status::Covered);
        assert_eq!(dsa.groups[&SharedShake], Status::Pending);
        for &group in live.groups.keys() {
            let changed = check(group.audits()[0]);
            let mut expected = live.groups.clone();
            expected.insert(group, Status::Review);
            if group == Ecdsa {
                expected.insert(Facade, Status::Pending);
            }
            assert_eq!(changed.groups, expected);
        }
        assert_eq!(check("scripts/check_shake.py").all.review, 1);
        assert!(!REQUIRED[&Ecdsa].contains("Ecdsa.P256.source"));
        assert!(!REQUIRED[&FastKeccak].contains("FastKeccak.missing"));
        assert!(!REQUIRED[&KeccakStream].contains("FastKeccak.fused"));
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
        let proof = simulated();
        let check = |changed: &str, beta| report(&names, beta, &proof, |g| status(g, changed));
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
