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
ADAPTERS = {"lean-crypto", "lean-ml-dsa", "lean-slh-dsa", "lean-ecdsa", "lean-keccak", "lean-keccak-lanes", "lean-shake"}
GATES = ("quality", "core", "adapters", "rust", "public_types", "security", "aggregate_fuzz",
         "benchmark_checks", "benchmarks", "dsa_benchmarks", "ecdsa_benchmarks")
WORKFLOWS = {
    "security-tests.yml": {"security"},
    "aggregate-fuzz.yml": {"aggregate_fuzz"},
    "benchmark-tests.yml": {"quality", "benchmark_checks"},
    "codspeed.yml": {"benchmarks", "dsa_benchmarks", "ecdsa_benchmarks"},
}
FORMAL_ONLY = {
    "scripts/check_fast_keccak.py", "scripts/check_keccak_stream.py",
    ".github/workflows/formal.yml", ".github/workflows/sphincs-source.yml",
    "scripts/check_ecdsa_facade.py", "scripts/ecdsa_limbs.py",
    ".github/workflows/lean-coverage.yml", ".github/workflows/lean-coverage-request.yml",
    "scripts/lean-coverage.sh",
    "scripts/dsa_ml_wrapper.py", "scripts/dsa_ml_embedded.py",
    "scripts/check_dsa.py", "scripts/dsa_mir.py", "scripts/dsa_native_mir.py",
    "scripts/check_lean_library.py", "scripts/check_native_sha2.py",
    "scripts/check_sphincs_v160.py", "scripts/sphincs_parallel.py",
    "scripts/check_ecdsa.py", "scripts/ecdsa_points.py",
    "scripts/extract_sphincs.py", "scripts/translate_sphincs.py",
    "scripts/dsa_ml_sampling.py",
    "scripts/dsa_slh_wrapper.py",
    "scripts/dsa_slh_batch.py",
    "scripts/test_translation.py", "scripts/prepare_rust_runtime.py", "scripts/prepare_batching.py",
    "scripts/check_verifier_reference.py", "scripts/check_verifier_conformance.py",
    "scripts/check_shake.py", "scripts/keccak_lanes.py",
    "scripts/check_cleanup.py", "scripts/cleanup_mir.py",
    "scripts/cleanup_dsa.py", "scripts/cleanup_buffers.py",
}
SCRIPTS = {
    "check-benchmark-adapters.sh": {"quality", "benchmark_checks"},
    "seed_fuzz.sh": {"security"},
    "seed_aggregate_fuzz.sh": {"aggregate_fuzz"},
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

    def required_jobs(self, event):
        # The Linux quality job also runs adapters, no_std and MSRV when selected.
        jobs = self.gates & {"quality"}
        if "core" in self.gates:
            jobs.add("test")
        if event in {"pull_request", "push"}:
            if "security" in self.gates:
                jobs.add("security")
            if "aggregate_fuzz" in self.gates:
                jobs.add("aggregate-fuzz")
            suites = self.gates & {"benchmarks", "dsa_benchmarks", "ecdsa_benchmarks"}
            if suites or "lean-keccak" in self.packages:
                jobs.add("codspeed")
        return sorted(jobs)

    def outputs(self, snapshot):
        packages = sorted(self.packages & snapshot.packages.keys())

        def features(wanted, names=packages):
            return ",".join(f"{name}/{feature}" for name in names
                            for feature in sorted(snapshot.packages[name]["features"] & wanted))

        native = {"v160", "fast-keccak"}
        adapters = {"ml-dsa", "slh-dsa", "p384", "p521", "asm"}
        shake = {"lean-shake", "lean-ml-dsa", "lean-slh-dsa", "lean-sphincs"}
        out = {gate: str(gate in self.gates).lower() for gate in GATES}
        out.update(
            packages="--workspace" if self.whole_workspace else " ".join(f"-p {name}" for name in packages),
            shared_shake=str(not shake.isdisjoint(packages)).lower(),
            keccak_benchmarks=str("lean-keccak" in packages).lower(),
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
        plan.full("Full workspace run", after)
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
            # Keccak imports the SIMD kernel and benchmark baseline by path.
            if path in {"crates/sphincs/src/hash/avx512.rs", "crates/sphincs/src/hash/batch.rs"}:
                dirty.add("lean-keccak")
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
        elif path in {"Cargo.toml", ".github/workflows/ci-changes.yml", ".github/workflows/rust.yml",
                      "scripts/ci_targets.py", "scripts/test_ci_targets.py"}:
            plan.full("Workspace or CI routing changed", after)
        elif path.startswith(".github/workflows/") and path.rsplit("/", 1)[-1] in WORKFLOWS:
            plan.gates.update(WORKFLOWS[path.rsplit("/", 1)[-1]])
        elif path in {"deny.toml", "rustfmt.toml"}:
            plan.gates.add("quality")
        elif path == "clippy.toml":
            dirty.update(after.packages)
        elif path.endswith(".md") or path.startswith(("formal/", "scripts/lean-coverage/")) or path in FORMAL_ONLY:
            continue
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
        plan.gates.update({"security", "benchmarks"})
    if production & {"lean-ml-dsa", "lean-slh-dsa", "lean-keccak-lanes", "lean-shake"}:
        plan.gates.add("dsa_benchmarks")
    if "lean-shake" in production:
        plan.gates.add("security")
    if "lean-ecdsa" in production:
        plan.gates.add("ecdsa_benchmarks")
    if "lean-sphincs" in tested:
        plan.gates.add("security")
    if production & CORE:
        plan.gates.update({"aggregate_fuzz", "benchmark_checks"})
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
    event = "push" if args.path else os.environ.get("GITHUB_EVENT_NAME", "workflow_dispatch")
    try:
        if args.path or event != "push":
            before, paths = after, args.path or []
        else:
            payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
            base, head = payload["before"], payload["after"]
            if not all(re.fullmatch(r"[0-9a-f]{40,64}", value) and int(value, 16) for value in (base, head)):
                raise ValueError("missing comparison revision")
            before, paths = Snapshot.load(base), changed_paths(base, head)
        plan = select(paths, before, after, force=event != "push")
    except (ValueError, KeyError, subprocess.CalledProcessError, OSError) as error:
        plan = Plan()
        plan.full(f"Cannot determine affected targets ({type(error).__name__})", after)
    outputs = plan.outputs(after)
    jobs = plan.required_jobs(event)
    outputs["required_jobs"] = json.dumps(jobs)
    print(json.dumps({"outputs": outputs, "packages": sorted(plan.packages), "reasons": plan.reasons}, indent=2))
    if path := os.environ.get("GITHUB_OUTPUT"):
        with open(path, "a", encoding="utf-8") as stream:
            for key, value in outputs.items():
                print(f"{key}={value}", file=stream)
    if path := os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(path, "a", encoding="utf-8") as stream:
            print("### Selected CI\n", file=stream)
            print("Packages: " + (", ".join(sorted(plan.packages)) or "none") + "\n", file=stream)
            print("Required jobs: " + (", ".join(jobs) or "selection only") + "\n", file=stream)
            for reason in plan.reasons:
                print(f"- {reason}", file=stream)


if __name__ == "__main__":
    main()
