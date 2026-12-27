"""Regression checks against stale, incomplete or falsely successful translation evidence."""
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import call, patch
from io import BytesIO
import sys
from urllib.error import HTTPError, URLError

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_sphincs_v160
import prepare_batching
import prepare_rust_runtime

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("translate_sphincs", ROOT / "scripts/translate_sphincs.py")
translation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(translation)
spec = importlib.util.spec_from_file_location("check_x86", ROOT / "formal/V160/check_x86.py")
x86 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(x86)


class TranslationGuards(unittest.TestCase):
    def setUp(self):
        cache = ROOT / "formal/.cache"
        cache.mkdir(exist_ok=True)
        self.temp = tempfile.TemporaryDirectory(prefix="translation-test-", dir=cache)
        self.root = Path(self.temp.name).resolve()
        self.assertTrue(self.root.is_relative_to(cache.resolve()))
        self.addCleanup(self.temp.cleanup)
        (self.root / "formal").mkdir()
        (self.root / "formal/extractor.json").write_text(json.dumps({"charon": {"version": "pinned"}}))
        self.run = self.root / "formal/.cache/extraction-runs/test"
        self.run.mkdir(parents=True)
        self.manifest = {"profile": "160-v1", "sources": {"source": "current"}, "charon_binary": {"sysroot": "default"}, "variants": []}
        for name in translation.extraction.VARIANTS:
            folder = self.run / name
            folder.mkdir()
            data = json.dumps({"has_errors": False, "charon_version": "pinned",
                               "translated": {"crate_name": "lean_sphincs"}}).encode()
            (folder / "lean_sphincs.llbc").write_bytes(data)
            self.manifest["variants"].append({"variant": name, "has_errors": False,
                "command": ["charon", "cargo", "--", *translation.extraction.cargo_args(name)],
                "rustflags": translation.extraction.VARIANTS[name][0],
                "sha256": hashlib.sha256(data).hexdigest()})
        self.save()
        for patcher in (patch.object(translation, "ROOT", self.root),
                        patch.object(translation.extraction, "source_snapshot", return_value={"source": "current"})):
            patcher.start()
            self.addCleanup(patcher.stop)

    def save(self):
        (self.run / "manifest.json").write_text(json.dumps(self.manifest))

    def alter_artifact(self, **changes):
        path = self.run / "sse2/lean_sphincs.llbc"
        data = json.loads(path.read_bytes())
        data.update(changes)
        content = json.dumps(data).encode()
        path.write_bytes(content)
        self.manifest["variants"][0]["sha256"] = hashlib.sha256(content).hexdigest()
        self.save()

    def test_complete_current_extraction_accepted(self):
        self.assertEqual(translation.load_extraction(self.run), self.manifest)

    def test_stale_source_rejected(self):
        self.manifest["sources"] = {"source": "old"}
        self.save()
        with self.assertRaisesRegex(RuntimeError, "source differs"):
            translation.load_extraction(self.run)

    def test_missing_configuration_rejected(self):
        self.manifest["variants"].pop()
        self.save()
        with self.assertRaisesRegex(RuntimeError, "exactly once"):
            translation.load_extraction(self.run)

    def test_duplicate_configuration_rejected(self):
        self.manifest["variants"].append(self.manifest["variants"][0])
        self.save()
        with self.assertRaisesRegex(RuntimeError, "exactly once"):
            translation.load_extraction(self.run)

    def test_different_stdlib_sysroot_rejected(self):
        self.manifest["charon_binary"]["sysroot"] = "full-mir"
        self.save()
        with self.assertRaisesRegex(RuntimeError, "pinned default Rust sysroot"):
            translation.load_extraction(self.run)

    def test_changed_artifact_rejected(self):
        (self.run / "sse2/lean_sphincs.llbc").write_bytes(b"changed")
        with self.assertRaisesRegex(RuntimeError, "hash differs"):
            translation.load_extraction(self.run)

    def test_errorful_extraction_rejected_even_with_matching_hash(self):
        self.alter_artifact(has_errors=True)
        with self.assertRaisesRegex(RuntimeError, "contains errors"):
            translation.load_extraction(self.run)

    def test_wrong_crate_rejected_even_with_matching_hash(self):
        self.alter_artifact(translated={"crate_name": "other"})
        with self.assertRaisesRegex(RuntimeError, "unexpected extracted crate"):
            translation.load_extraction(self.run)

    def test_incompatible_charon_rejected(self):
        self.alter_artifact(charon_version="wrong")
        with self.assertRaisesRegex(RuntimeError, "Charon version differs"):
            translation.load_extraction(self.run)

    def test_exit_zero_without_generated_lean_is_failure(self):
        result = subprocess.CompletedProcess([], 0, stdout="")
        self.assertFalse(translation.summarize(result, self.run)[0])

    def test_colored_diagnostic_prevents_false_success(self):
        (self.run / "Generated.lean").write_text("module")
        result = subprocess.CompletedProcess([], 0, stdout="[\x1b[91mError\x1b[39m] failed")
        success, diagnostics, _ = translation.summarize(result, self.run)
        self.assertFalse(success)
        self.assertIn("[Error] failed", diagnostics)

    def complete_inventory(self):
        (self.run / "translation.json").write_text(json.dumps({"crate": "lean_sphincs", "functions": [
            {"rust_name": name, "is_local": True, "is_opaque": False}
            for name in ("lean_sphincs::v160::verify", "lean_sphincs::v160::signing::key_gen", "lean_sphincs::v160::signing::sign")]}))
        (self.run / "Funs.lean").write_text("module\n")

    def test_empty_translation_cannot_count_as_whole_crate(self):
        (self.run / "translation.json").write_text(json.dumps({"crate": "lean_sphincs", "functions": []}))
        (self.run / "Funs.lean").write_text("module\n")
        result = subprocess.CompletedProcess([], 0, stdout="")
        self.assertFalse(translation.summarize(result, self.run)[0])

    def test_opaque_local_body_rejected(self):
        self.complete_inventory()
        path = self.run / "translation.json"
        data = json.loads(path.read_text())
        data["functions"][0]["is_opaque"] = True
        path.write_text(json.dumps(data))
        self.assertIn("opaque local function: lean_sphincs::v160::verify", translation.inspect_bindings(self.run)[0])

    def test_generated_proof_hole_rejected(self):
        self.complete_inventory()
        (self.run / "Funs.lean").write_text("def unfinished : Nat := by sorry\n")
        result = subprocess.CompletedProcess([], 0, stdout="")
        self.assertFalse(translation.summarize(result, self.run)[0])

    def test_external_templates_remain_explicit_obligations(self):
        self.complete_inventory()
        (self.run / "FunsExternal_Template.lean").write_text("axiom externalHash : Nat\n")
        problems, models = translation.inspect_bindings(self.run)
        self.assertEqual(problems, [])
        self.assertEqual(models, ["externalHash"])

    def test_complete_translation_is_distinct_from_correctness(self):
        self.complete_inventory()
        result = subprocess.CompletedProcess([], 0, stdout="")
        self.assertTrue(translation.summarize(result, self.run)[0])

    def complete_translation_report(self):
        destination = self.root / "translation"
        destination.mkdir()
        results = []
        for variant in self.manifest["variants"]:
            name = variant["variant"]
            folder = destination / name
            folder.mkdir()
            (folder / "Types.lean").write_text("module\n")
            (folder / "Funs.lean").write_text("module\ndef function := 0\n")
            inventory = {"crate": "lean_sphincs", "functions": [
                {"rust_name": n, "is_local": True, "is_opaque": False}
                for n in ("lean_sphincs::v160::verify", "lean_sphincs::v160::signing::key_gen", "lean_sphincs::v160::signing::sign")]}
            (folder / "translation.json").write_text(json.dumps(inventory))
            results.append({"variant": name, "translated": True,
                            "generated_sha256": translation.binding_hashes(folder)})
        report = {"profile": "160-v1", "sources": self.manifest["sources"], "results": results,
                  "translation_passed": True, "requested_toolchain": {"charon": {"version": "pinned"}},
                  "extraction_run": self.run.relative_to(self.root).as_posix(),
                  "extraction_manifest_sha256": hashlib.sha256((self.run / "manifest.json").read_bytes()).hexdigest()}
        (destination / "report.json").write_text(json.dumps(report))
        return destination

    def test_source_to_body_provenance_accepted(self):
        self.assertTrue(translation.load_translation(self.complete_translation_report())["translation_passed"])

    def test_complete_v160_matrix_accepted(self):
        for variant in self.manifest["variants"]:
            variant["command"].extend(["--features", "v160"])
        self.save()
        self.assertTrue(translation.load_translation(self.complete_translation_report())["translation_passed"])

    def test_retired_or_missing_profile_is_rejected(self):
        self.manifest["profile"] = "retired"
        self.save()
        destination = self.complete_translation_report()
        with self.assertRaisesRegex(RuntimeError, "different SPHINCS profile"):
            translation.load_translation(destination)

    def scalar_manifest(self):
        scalar, = [v for v in self.manifest["variants"] if v["variant"] == "scalar"]
        scalar["command"].extend(["--features", "v160"])
        self.manifest["variants"] = [scalar]
        self.save()
        return scalar

    def test_scalar_v160_cannot_certify_full_matrix(self):
        self.scalar_manifest()
        destination = self.complete_translation_report()
        self.assertTrue(translation.load_translation(destination, v160_scalar=True)["translation_passed"])
        with self.assertRaisesRegex(RuntimeError, "exactly once"):
            translation.load_translation(destination)

    def test_x86_reuses_original_scalar_tools(self):
        charon, driver, aeneas = (self.root / name for name in ("charon", "charon-driver", "aeneas"))
        for tool in (charon, driver, aeneas):
            tool.write_bytes(tool.name.encode())
        with patch.object(x86.scalar, "translation", translation), patch.object(
                subprocess, "check_output", return_value="pinned"):
            identity = translation.extraction.identity(charon)
            self.manifest.update(identity)
            self.scalar_manifest()
            dest = self.complete_translation_report()
            report = json.loads((dest / "report.json").read_bytes())
            report.update(translator_sha256=x86.sha(Path(translation.__file__).read_bytes()),
                          aeneas_binary={"sha256": x86.sha(aeneas.read_bytes())})
            data = json.dumps(report).encode()
            (dest / "report.json").write_bytes(data)
            parent = {"translation_report_sha256": x86.sha(data), "pins": {"rust": {"sources": report["sources"]}},
                      "backends": {"scalar": {"bodies": report["results"][0]["generated_sha256"]}}}
            self.assertEqual(x86.scalar_identity(parent, dest, charon, aeneas), identity)
            with patch.object(subprocess, "check_output", side_effect=["pinned", "other revision"]):
                with self.assertRaisesRegex(ValueError, "different scalar revision"):
                    x86.scalar_identity(parent, dest, charon, aeneas)
            for tool in (charon, driver, aeneas):
                with self.subTest(tool=tool.name):
                    tool.write_bytes(b"other binary")
                    with self.assertRaisesRegex(ValueError, "different scalar"):
                        x86.scalar_identity(parent, dest, charon, aeneas)
                    tool.write_bytes(tool.name.encode())

    def test_x86_profiles_continue_without_partial_coverage(self):
        for failures in ({"sse2"}, {"sse2", "avx2-asm"}, set()):
            root = self.root / f"profiles-{len(failures)}"
            root.mkdir()
            calls = []

            def check(name, folder):
                calls.append(name)
                if name in failures:
                    raise RuntimeError("local failure")
                return {"variant": name, "command": ["charon", "--", *translation.extraction.cargo_args(name, True)],
                        "rustflags": translation.extraction.VARIANTS[name][0]}, {name}

            with patch.object(x86, "record_bindings") as record, patch("sys.stderr"):
                if failures:
                    with self.assertRaisesRegex(RuntimeError, ", ".join(n for n in x86.X86 if n in failures)):
                        x86.run_profiles(root, check, lambda: None)
                    record.assert_not_called()
                else:
                    x86.run_profiles(root, check, lambda: None)
                    record.assert_called_once_with("V160", set(x86.X86))
            self.assertEqual(calls, ["sse2", "avx2", "sse2-asm", "avx2-asm"])
            for name in calls:
                result = json.loads((root / name / "result.json").read_bytes())
                self.assertEqual(result["passed"], name not in failures)
                self.assertEqual((root / name / "failure.log").exists(), name in failures)

    def test_changed_shared_inputs_stop_x86_profiles(self):
        from unittest.mock import Mock

        check = Mock(side_effect=RuntimeError("extraction failed"))
        with patch.object(x86, "record_bindings") as record, patch("sys.stderr"):
            with self.assertRaisesRegex(ValueError, "stale scalar"):
                x86.run_profiles(self.root, check, Mock(side_effect=ValueError("stale scalar")))
            self.assertEqual(check.call_count, 1)
            record.assert_not_called()

    def test_mixed_feature_sets_rejected(self):
        self.manifest["variants"][0]["command"].extend(["--features", "v160"])
        self.save()
        with self.assertRaisesRegex(RuntimeError, "different SPHINCS feature set"):
            translation.load_translation(self.complete_translation_report())

    def test_extra_backend_cannot_inherit_v160_evidence(self):
        self.scalar_manifest()["command"].extend(["--features", "fast-keccak"])
        self.save()
        with self.assertRaisesRegex(RuntimeError, "different SPHINCS feature set"):
            translation.load_translation(self.complete_translation_report(), v160_scalar=True)

    def test_wrong_cpu_configuration_rejected(self):
        self.manifest["variants"][0]["rustflags"] = "-C target-cpu=native"
        self.save()
        with self.assertRaisesRegex(RuntimeError, "different CPU flags"):
            translation.load_translation(self.complete_translation_report())

    def test_edited_generated_body_rejected(self):
        destination = self.complete_translation_report()
        (destination / "sse2/Funs.lean").write_text("module\ndef function := 1\n")
        with self.assertRaisesRegex(RuntimeError, "body or declaration inventory hash differs"):
            translation.load_translation(destination)

    def test_edited_declaration_inventory_rejected(self):
        destination = self.complete_translation_report()
        (destination / "avx2/translation.json").write_text("{}")
        with self.assertRaisesRegex(RuntimeError, "body or declaration inventory hash differs"):
            translation.load_translation(destination)

    def test_toolchain_changed_after_translation_rejected(self):
        destination = self.complete_translation_report()
        (self.root / "formal/extractor.json").write_text(json.dumps({"charon": {"version": "changed"}}))
        with self.assertRaisesRegex(RuntimeError, "toolchain pin changed"):
            translation.load_translation(destination)

    def test_extraction_manifest_changed_after_translation_rejected(self):
        destination = self.complete_translation_report()
        self.manifest["sources"] = {"source": "changed"}
        self.save()
        with self.assertRaisesRegex(RuntimeError, "manifest hash differs"):
            translation.load_translation(destination)

    def test_nonzero_exit_rejected_despite_generated_files(self):
        (self.run / "Generated.lean").write_text("module")
        result = subprocess.CompletedProcess([], 2, stdout="")
        self.assertFalse(translation.summarize(result, self.run)[0])


class ProofDownloads(unittest.TestCase):
    rev = "a" * 40
    digest = hashlib.sha256(b"module").hexdigest()

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.fetch = self.enterContext(patch("urllib.request.urlopen"))
        self.sleep = self.enterContext(patch("time.sleep"))

    def test_retry_one_transfer_and_reuse_verified_cache_offline(self):
        pin = {"revision": self.rev, "files": {"Lib/A.lean": self.digest, "Lib/B.lean": self.digest}}
        self.fetch.side_effect = [BytesIO(b"module"), URLError(TimeoutError()),
                                  HTTPError("", 429, "", {}, None), HTTPError("", 503, "", {}, None),
                                  BytesIO(b"module")]
        prepare_batching.prepare_modules("org/Lib", pin, False, self.root)
        self.assertEqual(self.sleep.call_args_list, [call(5), call(15), call(45)])
        self.assertEqual([c.args[0].split("/")[-1] for c in self.fetch.call_args_list],
                         ["A.lean", "B.lean", "B.lean", "B.lean", "B.lean"])
        self.fetch.reset_mock()
        prepare_batching.prepare_modules("org/Lib", pin, True, self.root)
        (self.root / "Lib/A.lean").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            prepare_batching.prepare_modules("org/Lib", pin, False, self.root)
        self.fetch.assert_not_called()

    def test_exhaustion_and_permanent_failures(self):
        pin = {"revision": self.rev, "files": {"Lib/A.lean": self.digest}}
        with self.assertRaisesRegex(ValueError, "missing cached"):
            prepare_batching.prepare_modules("org/Lib", pin, True, self.root)
        with self.assertRaisesRegex(RuntimeError, "invalid runtime"):
            prepare_rust_runtime.archive_url({"url": "https://github.com/org/Lib", "rev": "main"})
        self.fetch.assert_not_called()
        for failure, error, attempts in [(TimeoutError(), TimeoutError, 4),
                                         (HTTPError("", 404, "", {}, None), HTTPError, 1),
                                         (BytesIO(b"changed"), ValueError, 1)]:
            with self.subTest(error=error), self.assertRaises(error):
                self.fetch.side_effect = [failure] * attempts
                prepare_batching.prepare_modules("org/Lib", pin, False, self.root)
            self.assertEqual(self.fetch.call_count, attempts)
            self.assertEqual(self.sleep.call_count, attempts - 1)
            self.assertFalse((self.root / "Lib/A.lean").exists())
            self.fetch.reset_mock()
            self.sleep.reset_mock()

    def test_checkout_requires_revision_and_digest(self):
        module = "Scheme/Spec.lean"
        pin = {"scheme": {"repository": "ethereum/lean-sphincs", "revision": self.rev,
                          "files": {module: self.digest}},
               "model": {"repository": "leanEthereum/leanVM", "revision": "b" * 40, "files": {}}}
        checkout = self.root / ".cache/scheme"
        source = checkout / "formal" / module
        source.parent.mkdir(parents=True)
        (checkout / ".git").mkdir()
        source.write_bytes(b"changed")
        with (patch.object(check_sphincs_v160, "FORMAL", self.root),
              patch("subprocess.check_output", return_value=self.rev) as head):
            with self.assertRaisesRegex(ValueError, "hash differs"):
                check_sphincs_v160.reference_sources(pin)
            head.assert_called_once_with(["git", "rev-parse", "--verify", "HEAD"], cwd=checkout, text=True)
            source.write_bytes(b"module")
            self.assertEqual(check_sphincs_v160.reference_sources(pin), {module: b"module"})
            self.fetch.assert_not_called()
            pin["scheme"]["revision"] = "invalid"
            with self.assertRaisesRegex(ValueError, "invalid scheme revision"):
                check_sphincs_v160.reference_sources(pin)
            self.fetch.assert_not_called()
            pin["scheme"]["revision"] = "c" * 40
            self.fetch.return_value = BytesIO(b"module")
            self.assertEqual(check_sphincs_v160.reference_sources(pin), {module: b"module"})
            self.fetch.assert_called_once_with(
                f"https://raw.githubusercontent.com/ethereum/lean-sphincs/{'c' * 40}/formal/{module}", timeout=60)


if __name__ == "__main__":
    unittest.main()
