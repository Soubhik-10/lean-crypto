from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from ci_targets import (CORE, ADAPTERS, GATES, Snapshot, changed_paths, dependency_names,
                        lock_affected, main, select)


def snapshot(extra=None):
    dependencies = {
        "lean-sphincs": {"sha3", "lean-shake", "alloy-primitives"},
        "lean-aggregation": {"lean-sphincs"},
        "lean-verifier": {"alloy-primitives", "serde_json"},
        "lean-crypto": {"lean-sphincs", "lean-ml-dsa", "lean-slh-dsa", "lean-ecdsa"},
        "lean-ml-dsa": {"ml-dsa", "lean-keccak-lanes", "lean-shake"},
        "lean-slh-dsa": {"slh-dsa", "lean-keccak-lanes", "lean-shake"},
        "lean-ecdsa": {"p384", "p521"},
        "lean-keccak": {"lean-keccak-lanes"},
        "lean-keccak-lanes": {"wide"},
        "lean-shake": {"digest", "zeroize"},
    }
    packages = {name: {"path": f"crates/{name.removeprefix('lean-')}/",
                       "dependencies": deps, "production": deps,
                       "features": {"v160", "asm-keccak"} if name == "lean-sphincs" else set()}
                for name, deps in dependencies.items()}
    packages["lean-verifier"]["production"] = {"alloy-primitives"}
    packages["lean-aggregation"]["features"] = {"asm-keccak", "experimental-prover"}
    packages["lean-ecdsa"]["features"] = {"p384", "p521"}
    if extra:
        packages.update(extra)
    lock = {"version": 4, "package": [
        {"name": name, "version": "0.1.0", "dependencies": sorted(deps)}
        for name, deps in dependencies.items()
    ] + [{"name": name, "version": "1.0.0", "source": "registry+test", "checksum": "old"}
         for name in ("alloy-primitives", "sha3", "serde_json", "ml-dsa", "slh-dsa",
                      "p384", "p521", "wide", "digest", "zeroize")]}
    return Snapshot(packages, lock)


class SelectionTests(unittest.TestCase):
    def plan(self, *paths):
        state = snapshot()
        return select(paths, state, state)

    def test_signature_families_only_test_the_family_and_facade(self):
        for family in ("ml-dsa", "slh-dsa"):
            with self.subTest(family=family):
                plan = self.plan(f"crates/{family}/src/lib.rs")
                self.assertEqual(plan.packages, {f"lean-{family}", "lean-crypto"})
                self.assertEqual(plan.gates, {"quality", "rust", "adapters", "dsa_benchmarks"})
                self.assertEqual(plan.required_jobs("push"), ["codspeed", "quality"])
                outputs = plan.outputs(snapshot())
                self.assertEqual(outputs["rust"], "true")
                self.assertEqual(outputs["adapter_packages"], f"-p lean-crypto -p lean-{family}")

    def test_independent_curves_and_keccak_select_their_own_checks(self):
        shared = self.plan("crates/keccak-lanes/src/lib.rs")
        self.assertEqual(shared.packages, ADAPTERS - {"lean-ecdsa", "lean-shake"})
        self.assertIn("dsa_benchmarks", shared.gates)
        for crate in ("ecdsa", "keccak"):
            with self.subTest(crate=crate):
                state = snapshot()
                plan = select([f"crates/{crate}/src/lib.rs"], state, state)
                consumers = {"lean-crypto"} if crate == "ecdsa" else set()
                self.assertEqual(plan.packages, {f"lean-{crate}"} | consumers)
                expected = {"quality", "rust", "adapters"}
                if crate == "ecdsa":
                    expected.add("ecdsa_benchmarks")
                    out = plan.outputs(state)
                    self.assertEqual(out["no_std_features"], "lean-ecdsa/p384,lean-ecdsa/p521")
                    self.assertEqual(out["adapter_features"], out["no_std_features"])
                self.assertEqual(plan.gates, expected)

    def test_shared_shake_selects_all_native_consumers(self):
        plan = self.plan("crates/shake/src/lib.rs")
        self.assertTrue({"lean-shake", "lean-ml-dsa", "lean-slh-dsa", "lean-sphincs",
                         "lean-aggregation", "lean-crypto"} <= plan.packages)
        self.assertTrue({"adapters", "dsa_benchmarks", "security"} <= plan.gates)
        for crate in ("shake", "ml-dsa", "slh-dsa", "sphincs", "keccak", "verifier"):
            with self.subTest(crate=crate):
                out = self.plan(f"crates/{crate}/src/lib.rs").outputs(snapshot())
                self.assertEqual(out["shared_shake"], "false" if crate in {"keccak", "verifier"} else "true")
        for path in ("shake/src/lib.rs", "sphincs/tests/v160.rs", "ml-dsa/src/lib.rs",
                     "slh-dsa/src/lib.rs", "keccak-lanes/src/lib.rs", "crypto/benches/dsa.rs"):
            with self.subTest(path=path):
                out = self.plan(f"crates/{path}").outputs(snapshot())
                self.assertIn("-p lean-crypto", out["adapter_packages"])
                self.assertEqual("lean-sphincs/v160" in out["native_features"],
                                 path.startswith(("sphincs/", "shake/")))

    def test_facade_only_benchmarks_dsa_inputs(self):
        plan = self.plan("crates/crypto/src/sphincs.rs")
        self.assertEqual(plan.packages, {"lean-crypto"})
        self.assertEqual(plan.gates, {"quality", "rust", "adapters"})
        for path in ("src/dsa.rs", "src/lib.rs", "src/traits.rs", "Cargo.toml"):
            self.assertEqual(self.plan(f"crates/crypto/{path}").gates, plan.gates | {"dsa_benchmarks"})

    def test_codspeed_suites_share_only_the_workflow_and_manifest_inputs(self):
        for path in ("scripts/check-benchmark-adapters.sh", ".github/workflows/benchmark-tests.yml"):
            plan = self.plan(path)
            self.assertEqual(plan.required_jobs("push"), ["quality"])
            self.assertEqual(plan.outputs(snapshot())["benchmark_checks"], "true")
        for suite in ("dsa", "ecdsa"):
            for path in (f"codspeed_{suite}.rs", "Cargo.toml"):
                plan = self.plan(f"benchmarks/evm2/{suite}/{path}")
                self.assertEqual(plan.gates, {"quality", f"{suite}_benchmarks"})
        for path in ("benchmarks/evm2/codspeed.rs", "crates/sphincs/src/lib.rs",
                     "crates/ml-dsa/tests/vector.rs", "crates/slh-dsa/README.md", "crates/ecdsa/tests/p521.rs"):
            self.assertFalse({"dsa_benchmarks", "ecdsa_benchmarks"} & self.plan(path).gates)
        for path in ("benchmarks/evm2/Cargo.toml", "benchmarks/evm2/Cargo.lock", ".github/workflows/codspeed.yml"):
            self.assertTrue({"benchmarks", "dsa_benchmarks", "ecdsa_benchmarks"} <= self.plan(path).gates)

    def test_main_push_runs_affected_codspeed_suites(self):
        for family in ("ml-dsa", "sphincs", "ecdsa", "keccak"):
            plan = self.plan(f"crates/{family}/src/lib.rs")
            self.assertIn("codspeed", plan.required_jobs("push"))
        self.assertEqual(self.plan("README.md").required_jobs("push"), [])

    def test_sphincs_source_includes_all_consumers(self):
        plan = self.plan("crates/sphincs/src/params.rs")
        self.assertEqual(plan.packages, {"lean-sphincs", "lean-aggregation", "lean-crypto"})
        self.assertTrue({"security", "aggregate_fuzz", "benchmark_checks", "benchmarks"} <= plan.gates)
        self.assertNotIn("lean-ml-dsa", plan.packages)

    def test_shared_keccak_sources_keep_signer_checks_and_add_keccak(self):
        other = "crates/sphincs/src/hash/other.rs"
        signer = self.plan(other)
        self.assertNotIn("lean-keccak", signer.packages)
        self.assertEqual(signer.outputs(snapshot())["keccak_benchmarks"], "false")
        for name in ("avx512.rs", "batch.rs"):
            shared = "crates/sphincs/src/hash/" + name
            for paths in ((shared,), (shared, other), (other, shared)):
                with self.subTest(paths=paths):
                    plan = self.plan(*paths)
                    self.assertEqual(plan.packages, signer.packages | {"lean-keccak"})
                    self.assertEqual(plan.gates, signer.gates)
                    out = plan.outputs(snapshot())
                    self.assertIn("-p lean-keccak", out["adapter_packages"])
                    self.assertEqual(out["keccak_benchmarks"], "true")
                    self.assertIn("codspeed", plan.required_jobs("push"))

    def test_sphincs_vectors_keep_security_checks_without_benchmarks(self):
        for fixture in ("known_answer.hex", "v160/known_answer.hex"):
            plan = self.plan("crates/sphincs/tests/vectors/" + fixture)
            self.assertIn("lean-aggregation", plan.packages)
            self.assertIn("security", plan.gates)
            self.assertNotIn("benchmarks", plan.gates)

    def test_verifier_source_selects_consumers(self):
        plan = self.plan("crates/verifier/src/lib.rs")
        self.assertEqual(plan.packages, {"lean-verifier"})
        self.assertEqual(plan.gates, {"quality", "rust", "core", "public_types",
                                      "aggregate_fuzz", "benchmark_checks"})

    def test_formal_inputs_do_not_expand_push_checks(self):
        paths = ("formal/NewLibrary/Proof.lean", "formal/Dsa/ml-dsa.json", "scripts/check_dsa.py",
                 "scripts/check_native_sha2.py", "scripts/check_verifier_conformance.py",
                 "scripts/check_sphincs_v160.py", "scripts/sphincs_parallel.py",
                 ".github/workflows/formal.yml", ".github/workflows/sphincs-source.yml",
                 ".github/workflows/lean-coverage.yml", ".github/workflows/lean-coverage-request.yml",
                 "scripts/lean-coverage.sh",
                 "scripts/lean-coverage/src/main.rs", "scripts/lean-coverage/v160.txt",
                 "scripts/check_shake.py", "scripts/keccak_lanes.py", "scripts/check_keccak_stream.py")
        self.assertEqual(self.plan(*paths).gates, set())
        self.assertEqual(self.plan(*paths, ".github/workflows/security-tests.yml").gates, {"security"})
        self.assertEqual(self.plan(*paths, "scripts/seed_fuzz.sh").gates, {"security"})
        source = "crates/ml-dsa/src/lib.rs"
        self.assertEqual(self.plan(*paths, source), self.plan(source))

    def test_docs_skip_heavy_checks_but_crate_docs_are_compiled(self):
        self.assertEqual(self.plan("README.md", "formal/README.md").gates, set())
        plan = self.plan("crates/ml-dsa/README.md")
        self.assertEqual(plan.packages, {"lean-ml-dsa", "lean-crypto"})
        self.assertEqual(plan.gates, {"quality", "rust", "adapters"})

    def test_both_sides_of_a_move_are_classified(self):
        plan = self.plan("crates/ml-dsa/src/old.rs", "crates/verifier/src/new.rs")
        self.assertEqual(plan.packages, {"lean-ml-dsa", "lean-crypto", "lean-verifier"})

    def test_unknown_paths_routing_and_manual_runs_run_everything(self):
        state = snapshot()
        for path in ("new-shared-input.toml", "scripts/new_check.py",
                     "scripts/ci_targets.py", ".github/workflows/ci-changes.yml",
                     ".github/workflows/rust.yml", "Cargo.toml"):
            with self.subTest(path=path):
                self.assertEqual(self.plan(path).gates, set(GATES))
        self.assertEqual(select([], state, state, True).gates, set(GATES))

    def test_new_crate_requires_an_explicit_mapping(self):
        state = snapshot({"lean-new": {"path": "crates/new/", "dependencies": set(),
                                      "production": set(), "features": set()}})
        self.assertEqual(select(["crates/new/src/lib.rs"], state, state).gates, set(GATES))

    def test_lock_changes_follow_the_changed_dependency_not_every_crate(self):
        before, after = snapshot(), snapshot()
        for state in (before, after):
            next(item for item in state.lock["package"] if item["name"] == "ml-dsa")["dependencies"] = ["math 1.0.0"]
            state.lock["package"].extend(
                {"name": "math", "version": version, "source": "registry+test", "checksum": "old"}
                for version in ("1.0.0", "2.0.0"))
        after.lock["package"][-1]["checksum"] = "new"
        self.assertEqual(lock_affected(before, after), set())
        after.lock["package"][-2]["checksum"] = "new"
        self.assertEqual(lock_affected(before, after), {"lean-ml-dsa", "lean-crypto"})
        plan = select(["Cargo.lock"], before, after)
        self.assertEqual(plan.packages, {"lean-ml-dsa", "lean-crypto"})
        self.assertIn("dsa_benchmarks", plan.gates)
        self.assertNotIn("core", plan.gates)

    def test_library_and_dev_only_lock_updates_have_different_benchmark_scope(self):
        for dependency, benchmarked in (("serde_json", False), ("sha3", True)):
            before, after = snapshot(), snapshot()
            next(item for item in after.lock["package"] if item["name"] == dependency)["checksum"] = "new"
            plan = select(["Cargo.lock"], before, after)
            self.assertEqual("benchmarks" in plan.gates, benchmarked)
            self.assertIn("lean-sphincs" if benchmarked else "lean-verifier", plan.packages)

    def test_output_cargo_features_are_package_qualified(self):
        state = snapshot()
        state.packages["lean-crypto"]["features"] = {"ml-dsa", "slh-dsa", "asm-keccak"}
        out = select(["crates/sphincs/src/lib.rs"], state, state).outputs(state)
        self.assertEqual(out["native_features"], "lean-sphincs/v160")
        self.assertEqual(out["assembly_features"],
                         "lean-aggregation/asm-keccak,lean-crypto/asm-keccak,lean-sphincs/asm-keccak,lean-sphincs/v160")
        self.assertEqual(out["prover_features"],
                         "lean-aggregation/asm-keccak,lean-aggregation/experimental-prover,"
                         "lean-crypto/asm-keccak,lean-sphincs/asm-keccak")
        self.assertNotIn("lean-ml-dsa", out["packages"])
        self.assertEqual(out["adapter_features"], "lean-crypto/ml-dsa,lean-crypto/slh-dsa")
        full = select([], state, state, True).outputs(state)
        self.assertEqual(full["packages"], "--workspace")
        self.assertEqual(full["shared_shake"], "true")
        self.assertEqual(full["keccak_benchmarks"], "true")
        self.assertIn("-p lean-crypto", full["adapter_packages"])
        self.assertNotIn("lean-sphincs", full["adapter_packages"])

    def test_removed_dependency_still_retests_its_previous_consumer(self):
        before, after = snapshot(), snapshot()
        after.packages["lean-crypto"]["dependencies"] = set()
        plan = select(["crates/ml-dsa/src/lib.rs"], before, after)
        self.assertEqual(plan.packages, {"lean-ml-dsa", "lean-crypto"})

    def test_git_paths_include_deletions_and_both_rename_paths(self):
        raw = (b"M\0README.md\0R100\0crates/sphincs/src/old.rs\0"
               b"crates/verifier/src/new.rs\0D\0path with\na newline.rs\0")
        with patch("ci_targets.git", return_value=raw):
            self.assertEqual(changed_paths("base", "head"), [
                "README.md", "crates/sphincs/src/old.rs", "crates/verifier/src/new.rs",
                "path with\na newline.rs",
            ])

    def test_manifest_dependencies_include_optional_target_and_test_consumers(self):
        manifest = {
            "dependencies": {"renamed": {"workspace": True, "optional": True}},
            "dev-dependencies": {"test-only": "1"},
            "target": {"cfg(unix)": {"build-dependencies": {"builder": "1"}}},
        }
        shared = {"renamed": {"package": "lean-sphincs", "path": "../sphincs"}}
        self.assertEqual(dependency_names(manifest, shared, True),
                         {"lean-sphincs", "test-only", "builder"})
        self.assertEqual(dependency_names(manifest, shared, False), {"lean-sphincs", "builder"})

    def test_event_comparisons_and_fallback_publish_the_complete_plan(self):
        base, head = "a" * 40, "b" * 40
        cases = [
            ("pull_request", {"pull_request": {"base": {"sha": base}, "head": {"sha": head}}}, None),
            ("push", {"before": base, "after": head}, base),
            ("push", {"before": "0" * 40, "after": head}, None),
            ("schedule", {}, None),
            ("workflow_dispatch", {}, None),
        ]
        for event, payload, comparison in cases:
            with self.subTest(event=event, comparison=comparison), tempfile.TemporaryDirectory() as directory:
                event_path, output, summary = [Path(directory) / name for name in ("event", "output", "summary")]
                event_path.write_text(json.dumps(payload), encoding="utf-8")
                env = {"GITHUB_EVENT_NAME": event, "GITHUB_EVENT_PATH": str(event_path),
                       "GITHUB_OUTPUT": str(output), "GITHUB_STEP_SUMMARY": str(summary)}
                with patch.dict(os.environ, env, clear=True), patch("sys.argv", ["ci_targets.py"]), \
                     patch("ci_targets.Snapshot.load", return_value=snapshot()) as load, \
                     patch("ci_targets.changed_paths", return_value=["crates/ml-dsa/src/lib.rs"]) as paths, \
                     redirect_stdout(io.StringIO()) as stdout:
                    main()
                result = json.loads(stdout.getvalue())
                outputs = dict(line.split("=", 1) for line in output.read_text().splitlines())
                self.assertEqual(outputs, result["outputs"])
                self.assertIn("Selected CI", summary.read_text())
                if comparison:
                    paths.assert_called_once_with(comparison, head)
                    self.assertEqual(load.call_args.args, (comparison,))
                    self.assertEqual(result["packages"], ["lean-crypto", "lean-ml-dsa"])
                    self.assertEqual(outputs["dsa_benchmarks"], "true")
                    self.assertIn("codspeed", json.loads(outputs["required_jobs"]))
                else:
                    paths.assert_not_called()
                    self.assertTrue(all(outputs[gate] == "true" for gate in GATES))
                    self.assertEqual(outputs["packages"], "--workspace")
                    self.assertIn("lean-sphincs/v160", outputs["native_features"])
                    self.assertIn("-p lean-crypto", outputs["adapter_packages"])
                    jobs = {"quality", "test"}
                    if event in {"pull_request", "push"}:
                        jobs.update({"security", "aggregate-fuzz", "codspeed"})
                    self.assertEqual(set(json.loads(outputs["required_jobs"])), jobs)


if __name__ == "__main__":
    unittest.main()
