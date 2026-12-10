"""Check leanVM's executable scheme against the pinned normative leanSPHINCS sources."""
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]


def check(reference):
    pin = json.loads((ROOT / "formal/upstream.json").read_text(encoding="utf-8"))
    canonical = pin["scheme"]
    if canonical["repository"] != "ethereum/lean-sphincs" or not all(
        re.fullmatch("[0-9a-f]{40}", revision) for revision in (pin["revision"], canonical["revision"])
    ):
        raise ValueError("invalid scheme reference")
    for module in ("Scheme/Spec", "Scheme/Keccak", "Scheme/Shake", "Model/SignatureScheme"):
        path = f"formal/{module}.lean"
        url = f"https://raw.githubusercontent.com/{canonical['repository']}/{canonical['revision']}/{path}"
        with urlopen(url, timeout=30) as response:
            expected = response.read().decode("utf-8").splitlines()
        vendored = subprocess.check_output(
            ["git", "-C", str(reference), "show", f"{pin['revision']}:formal/lean_sphincs/LeanSphincs/{module}.lean"]
        ).decode("utf-8")
        # leanVM places the standalone modules under its LeanSphincs import root.
        actual = re.sub(r"(?m)^((?:public )?import (?:all )?)LeanSphincs\.", r"\1", vendored)
        if actual.splitlines() != expected:
            raise ValueError(f"leanVM differs from the canonical source in {module}")
    print(f"Checked the canonical SPHINCS scheme at {canonical['revision']}", flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
