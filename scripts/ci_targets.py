#!/usr/bin/env python3
"""Select CI from Git changes and Cargo dependencies; never modify repository files."""

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CORE = {"lean-sphincs", "lean-aggregation", "lean-verifier"}
ADAPTERS = {"lean-crypto", "lean-ml-dsa", "lean-slh-dsa", "lean-ecdsa", "lean-keccak"}
GATES = ("quality", "core", "adapters", "rust", "public_types", "library_proofs", "sphincs_proofs",
         "sphincs_source", "verifier_proofs", "security", "aggregate_fuzz",
         "benchmark_checks", "benchmarks", "dsa_benchmarks", "ecdsa_benchmarks")
WORKFLOWS = {
    "rust.yml": {"quality", "rust"},
    "formal.yml": {"library_proofs", "sphincs_proofs", "verifier_proofs"},
    "sphincs-source.yml": {"sphincs_source"},
    "security-tests.yml": {"security"},
    "aggregate-fuzz.yml": {"aggregate_fuzz"},
    "benchmark-tests.yml": {"benchmark_checks"},
    "codspeed.yml": {"benchmarks", "dsa_benchmarks", "ecdsa_benchmarks"},
}
SCRIPTS = {
    "check_dsa.py": {"library_proofs"},
    "dsa_mir.py": {"library_proofs"},
    "dsa_native_mir.py": {"library_proofs"},
    "check_lean_library.py": {"library_proofs", "sphincs_proofs", "sphincs_source"},
    "check_sphincs_spec.py": {"sphincs_proofs", "sphincs_source"},
    "prepare_formal.py": {"sphincs_proofs"},
    "run_formal.py": {"sphincs_proofs"},
    "test_run_formal.py": {"sphincs_proofs"},
    "check_formal_rejection.py": {"sphincs_proofs"},
    "extract_sphincs.py": {"sphincs_source"},
    "translate_sphincs.py": {"sphincs_source"},
    "check_sphincs_source.py": {"sphincs_source"},
    "test_translation.py": {"sphincs_source"},
    "prepare_rust_runtime.py": {"sphincs_source"},
    "prepare_batching.py": {"sphincs_source"},
    "check_verifier_reference.py": {"verifier_proofs"},
    "check_verifier_conformance.py": {"verifier_proofs"},
    "seed_fuzz.sh": {"security"},
    "seed_aggregate_fuzz.sh": {"aggregate_fuzz"},
    "sync_vectors.sh": {"security", "sphincs_proofs"},
}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, stderr=subprocess.PIPE)


def dependency_names(manifest, shared, include_dev):
    names = set()
    tables = [manifest, *manifest.get("target", {}).values()]
    for table in tables:
        for kind in ("dependencies", "build-dependencies", "dev-dependencies"):
            if kind == "dev-dependencies" and not include_dev:
                continue
            for alias, spec in table.get(kind, {}).items():
                if isinstance(spec, dict) and spec.get("workspace"):
                    spec = shared[alias]
                names.add(spec.get("package", alias) if isinstance(spec, dict) else alias)
    return names


@dataclass
class Snapshot:
    packages: dict
    lock: dict

    @classmethod
    def load(cls, ref):
        root = tomllib.loads(git("show", f"{ref}:Cargo.toml").decode())
        shared = root["workspace"].get("dependencies", {})
        packages = {}
        for raw in git("ls-tree", "-r", "--name-only", "-z", ref, "--", "crates").split(b"\0"):
            path = raw.decode("utf-8")
            if not re.fullmatch(r"crates/[^/]+/Cargo\.toml", path):
                continue
            manifest = tomllib.loads(git("show", f"{ref}:{path}").decode())
            name = manifest["package"]["name"]
            if not re.fullmatch(r"[a-zA-Z0-9_][a-zA-Z0-9_-]*", name) or name in packages:
                raise ValueError("invalid or duplicate workspace package")
            packages[name] = {
                "path": path.removesuffix("Cargo.toml"),
                "dependencies": dependency_names(manifest, shared, True),
                "production": dependency_names(manifest, shared, False),
                "features": set(manifest.get("features", {})),
            }
        if not packages:
            raise ValueError("workspace packages not found")
        return cls(packages, tomllib.loads(git("show", f"{ref}:Cargo.lock").decode()))


def dependents(changed, *snapshots):
    reverse = defaultdict(set)
    for snapshot in snapshots:
        for name, package in snapshot.packages.items():
            for dep in package["dependencies"]:
                reverse[dep].add(name)
    result = set(changed)
    pending = deque(changed)
    while pending:
        for parent in reverse[pending.popleft()] - result:
            result.add(parent)
            pending.append(parent)
    return result


def lock_graph(snapshot, production):
    records, by_name = {}, defaultdict(set)
    for package in snapshot.lock["package"]:
        key = (package["name"], package["version"], package.get("source", ""))
        record = dict(package)
        deps = record.get("dependencies", [])
        if production and not key[2] and key[0] in snapshot.packages:
            allowed = snapshot.packages[key[0]]["production"]
            deps = [dep for dep in deps if dep.split()[0] in allowed]
        record["dependencies"] = sorted(deps)
        records[key] = record
        by_name[key[0]].add(key)
    reverse = defaultdict(set)
    for parent, record in records.items():
        for dep in record["dependencies"]:
            parts = dep.split()
            candidates = by_name[parts[0]]
            if len(parts) > 1:
                candidates = {key for key in candidates if key[1] == parts[1]}
            if not candidates:
                raise ValueError("unresolved lockfile dependency")
            for child in candidates:
                reverse[child].add(parent)
    return records, reverse


def lock_affected(before, after, production=False):
    if (before.lock.keys() | after.lock.keys()) - {"version", "package"}:
        raise ValueError("unknown lockfile metadata")
    if before.lock.get("version") != after.lock.get("version"):
        raise ValueError("lockfile format changed")
    graphs = [lock_graph(snapshot, production) for snapshot in (before, after)]
    left, right = graphs[0][0], graphs[1][0]
    changed = {key for key in left.keys() | right.keys() if left.get(key) != right.get(key)}
    affected = set()
    for records, reverse in graphs:
        reached = set(changed & records.keys())
        pending = deque(reached)
        while pending:
            for parent in reverse[pending.popleft()] - reached:
                reached.add(parent)
                pending.append(parent)
        affected.update(key[0] for key in reached if not key[2])
    return affected & (before.packages.keys() | after.packages.keys())


@dataclass
class Plan:
    gates: set = field(default_factory=set)
    packages: set = field(default_factory=set)
    reasons: list = field(default_factory=list)
    whole_workspace: bool = False

    def full(self, reason, snapshot):
        self.whole_workspace = True
        self.gates.update(GATES)
        self.packages.update(snapshot.packages)
        self.reasons.append(reason)

    def outputs(self, snapshot):
        packages = sorted(self.packages & snapshot.packages.keys())

        def features(wanted, names=packages):
            return ",".join(f"{name}/{feature}" for name in names
                            for feature in sorted(snapshot.packages[name]["features"] & wanted))

        native = {"v160", "fast-keccak"}
        adapters = {"ml-dsa", "slh-dsa", "p384", "p521", "asm"}
        out = {gate: str(gate in self.gates).lower() for gate in GATES}
        out.update(
            packages="--workspace" if self.whole_workspace else " ".join(f"-p {name}" for name in packages),
            adapter_packages=" ".join(
                f"-p {name}" for name in packages if name not in CORE),
            native_features=features(native),
            assembly_features=features(native | {"asm-keccak"}),
            no_std_features=features({"v160"} | (adapters - {"asm"})),
            adapter_features=features(adapters, [name for name in packages if name not in CORE]),
            prover_features=features({"asm-keccak", "experimental-prover"}),
        )
        return out


def select(paths, before, after, force=False):
    plan = Plan()
    if force:
        plan.full("Scheduled or manual full run", after)
        return plan
    if not (before.packages.keys() | after.packages.keys()) <= CORE | ADAPTERS:
        plan.full("New workspace package needs an explicit CI mapping", after)
        return plan
    dirty, tested, production = set(), set(), set()
    owners = {item["path"]: name for snapshot in (before, after)
              for name, item in snapshot.packages.items()}
    for path in paths:
        owner = next((name for prefix, name in owners.items() if path.startswith(prefix)), None)
        if owner:
            dirty.add(owner)
            if not path.endswith(".md"):
                tested.add(owner)
            relative = path[len(next(prefix for prefix in owners if path.startswith(prefix))):]
            if not relative.startswith(("tests/", "benches/", "examples/")) and not path.endswith(".md"):
                production.add(owner)
                if owner == "lean-crypto" and relative in {"Cargo.toml", "src/lib.rs", "src/traits.rs", "src/dsa.rs"}:
                    plan.gates.add("dsa_benchmarks")
            continue
        if path == "Cargo.lock":
            affected = lock_affected(before, after)
            dirty.update(affected)
            tested.update(affected)
            production.update(lock_affected(before, after, True))
            plan.gates.add("quality")
        elif path in {"Cargo.toml", ".github/workflows/ci-changes.yml", "scripts/ci_targets.py",
                      "scripts/test_ci_targets.py"}:
            plan.full("Workspace or CI routing changed", after)
        elif path.startswith(".github/workflows/") and path.rsplit("/", 1)[-1] in WORKFLOWS:
            gates = WORKFLOWS[path.rsplit("/", 1)[-1]]
            plan.gates.update(gates)
            if "rust" in gates:
                plan.packages.update(after.packages)
        elif path in {"deny.toml", "rustfmt.toml"}:
            plan.gates.add("quality")
        elif path == "clippy.toml":
            dirty.update(after.packages)
        elif path.endswith(".md"):
            continue
        elif path.startswith("formal/Verifier/"):
            plan.gates.add("verifier_proofs")
        elif path.startswith(("formal/Adapters/", "formal/Dsa/")):
            plan.gates.add("library_proofs")
        elif path == "formal/LeanCrypto.lean" or path.startswith("formal/LeanCrypto/"):
            plan.gates.update({"library_proofs", "sphincs_proofs", "sphincs_source"})
        elif path.startswith(("formal/RustCrypto/", "formal/Runtime/", "formal/Batching/")):
            plan.gates.add("sphincs_source")
        elif path.startswith(("formal/Implementation", "formal/Current/")) or path in {
            "formal/upstream.json", "formal/ethlib.json", "formal/extractor.json",
            "formal/lean-toolchain", "formal/lakefile.toml", "formal/lake-manifest.json",
        }:
            plan.gates.update({"sphincs_proofs", "sphincs_source"})
            if path in {"formal/lean-toolchain", "formal/lakefile.toml", "formal/lake-manifest.json"}:
                plan.gates.add("library_proofs")
        elif path.startswith("scripts/") and path.removeprefix("scripts/") in SCRIPTS:
            plan.gates.update(SCRIPTS[path.removeprefix("scripts/")])
        elif path.startswith("testing/public-types/"):
            plan.gates.update({"quality", "public_types"})
        elif path.startswith("testing/"):
            plan.gates.update({"quality", "security", "aggregate_fuzz"})
        elif path.startswith("fuzz/fuzz_targets/aggregate_"):
            plan.gates.add("aggregate_fuzz")
        elif path.startswith("fuzz/fuzz_targets/"):
            plan.gates.add("security")
        elif path.startswith("fuzz/"):
            plan.gates.update({"quality", "security", "aggregate_fuzz"})
        elif path.startswith("benchmarks/evm2/dsa/"):
            plan.gates.update({"quality", "dsa_benchmarks"})
        elif path.startswith("benchmarks/evm2/ecdsa/"):
            plan.gates.update({"quality", "ecdsa_benchmarks"})
        elif path.startswith("benchmarks/"):
            plan.gates.update({"quality", "benchmark_checks", "benchmarks"})
            if path in {"benchmarks/evm2/Cargo.toml", "benchmarks/evm2/Cargo.lock"}:
                plan.gates.update({"dsa_benchmarks", "ecdsa_benchmarks"})
        else:
            plan.full("Unmapped file: run the complete suite", after)
    plan.packages.update(dependents(dirty, before, after) & after.packages.keys())
    if plan.packages:
        plan.gates.update({"quality", "rust"})
    if plan.packages & CORE:
        plan.gates.update({"core", "public_types"})
    if plan.packages & ADAPTERS:
        plan.gates.add("adapters")
    if "lean-sphincs" in production:
        plan.gates.update({"library_proofs", "sphincs_proofs", "sphincs_source", "security", "benchmarks"})
    if "lean-ml-dsa" in production:
        plan.gates.add("library_proofs")
    if production & {"lean-ml-dsa", "lean-slh-dsa"}:
        plan.gates.add("dsa_benchmarks")
    if "lean-ecdsa" in production:
        plan.gates.add("ecdsa_benchmarks")
    if "lean-sphincs" in tested:
        plan.gates.update({"sphincs_proofs", "security"})
    if production & CORE:
        plan.gates.update({"aggregate_fuzz", "benchmark_checks"})
    if "lean-verifier" in tested | production:
        plan.gates.add("verifier_proofs")
    return plan


def changed_paths(base, head):
    raw = git("diff", "--name-status", "-z", "--find-renames", base, head, "--").split(b"\0")
    paths, i = [], 0
    while i < len(raw) and raw[i]:
        status = raw[i].decode("ascii")
        count = 2 if status.startswith(("R", "C")) else 1
        paths.extend(item.decode("utf-8", errors="surrogateescape") for item in raw[i + 1:i + count + 1])
        i += count + 1
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--path", action="append", help="Preview selection for a path instead of the event diff")
    args = parser.parse_args()
    after = Snapshot.load("HEAD")
    try:
        event = os.environ.get("GITHUB_EVENT_NAME", "workflow_dispatch")
        payload_path = os.environ.get("GITHUB_EVENT_PATH")
        payload = json.loads(Path(payload_path).read_text()) if payload_path else {}
        force = not args.path and event not in {"pull_request", "push"}
        if args.path or force:
            before, paths = after, args.path or []
        else:
            base = payload["pull_request"]["base"]["sha"] if event == "pull_request" else payload["before"]
            head = payload["pull_request"]["head"]["sha"] if event == "pull_request" else payload["after"]
            if not all(re.fullmatch(r"[0-9a-f]{40,64}", value) and int(value, 16) for value in (base, head)):
                raise ValueError("missing comparison revision")
            if event == "pull_request":
                base = git("merge-base", base, head).decode().strip()
            before, paths = Snapshot.load(base), changed_paths(base, head)
        plan = select(paths, before, after, force)
    except (ValueError, KeyError, subprocess.CalledProcessError, OSError) as error:
        plan = Plan()
        plan.full(f"Cannot determine affected targets ({type(error).__name__})", after)
    outputs = plan.outputs(after)
    print(json.dumps({"outputs": outputs, "packages": sorted(plan.packages), "reasons": plan.reasons}, indent=2))
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a", encoding="utf-8") as stream:
            for key, value in outputs.items():
                print(f"{key}={value}", file=stream)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as stream:
            print("### Selected CI\n", file=stream)
            print("Packages: " + (", ".join(sorted(plan.packages)) or "none") + "\n", file=stream)
            print("Checks: " + (", ".join(sorted(plan.gates)) or "documentation only") + "\n", file=stream)
            for reason in plan.reasons:
                print(f"- {reason}", file=stream)


if __name__ == "__main__":
    main()
