#!/usr/bin/env python3
"""Install only this repository's extra modules/targets into the ignored pinned build."""
import hashlib
import json
from pathlib import Path
import shutil

root = Path(__file__).resolve().parents[1]
reference = root / "formal/.cache/leanVM/formal/lean_sphincs"
config = reference / "lakefile.toml"
marker = "\n# Local implementation proof targets (prepare_formal.py)\n"
original = config.read_text(encoding="utf-8").split(marker)[0]
pin = json.loads((root / "formal/upstream.json").read_text())
assert (reference / "lean-toolchain").read_text().strip() == pin["toolchain"]
assert "skipKernelTC" not in original and "debug." not in original
files = []
for library in ("LeanCrypto", "Implementation"):
    base = root / "formal" / library
    files += [base.with_suffix(".lean"), *sorted(base.rglob("*.lean"))]
for source in files:
    target = reference / source.relative_to(root / "formal")
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)

config.write_text(original + marker + '''
[[lean_lib]]
name = "LeanCrypto"
roots = ["LeanCrypto", "LeanCrypto.Audit"]

[[lean_lib]]
name = "Implementation"
roots = ["Implementation", "Implementation.Axioms"]

[[lean_exe]]
name = "implementation-kat"
root = "Implementation.Compare"

[[lean_exe]]
name = "native-kat"
root = "Implementation.PublicCompare"
''', encoding="utf-8")
provenance = {str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
(root / "formal/.cache/implementation-sources.json").write_text(json.dumps(provenance, indent=2) + "\n")
