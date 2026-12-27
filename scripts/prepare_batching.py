#!/usr/bin/env python3
"""Fetch hash-pinned EthLib source files for the standalone batching proof package."""
import argparse
import hashlib
from http.client import IncompleteRead
import json
from pathlib import Path
import re
import sys
import time
import urllib.error
import urllib.request

ROOT = Path(__file__).resolve().parents[1]


def download(url):
    """Retry just the transfer, leaving pin checks and proof work to the caller."""
    for delay in (5, 15, 45, None):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                return response.read()
        except (urllib.error.URLError, TimeoutError, ConnectionError, IncompleteRead) as error:
            if isinstance(error, urllib.error.HTTPError):
                retry = error.code in (408, 429, 500, 502, 503, 504)
                error.close()
            else:
                retry = isinstance(getattr(error, "reason", error), (TimeoutError, ConnectionError, IncompleteRead))
            if not retry or delay is None:
                raise
            print(f"{url}: {error}, retrying in {delay}s", file=sys.stderr, flush=True)
            time.sleep(delay)


def prepare(offline=False):
    pin = json.loads((ROOT / "formal/ethlib.json").read_text(encoding="utf-8"))
    if pin["repository"] != "ethereum/EthLib":
        raise ValueError("unexpected specification identity")
    if (ROOT / "formal/lean-toolchain").read_text(encoding="utf-8-sig").strip() != pin["toolchain"]:
        raise ValueError("batching proof toolchain differs from its specification pin")
    prepare_modules(pin["repository"], pin, offline)
    proof_cache = ROOT / "formal/.cache/ethlib-proofs"
    prepare_modules(pin["repository"], {"revision": pin["revision"], "files": pin["proof_files"]}, offline, proof_cache)
    prepare_modules("Verified-zkEVM/PolyFun", pin["polyfun"], offline, proof_cache)


def prepare_modules(repository, pin, offline, cache=None):
    if not re.fullmatch(r"[0-9a-f]{40}", pin["revision"]):
        raise ValueError("invalid EthLib revision")
    cache = cache or ROOT / "formal/.cache/ethlib-models"
    namespace = repository.split("/")[-1] + "/"
    for name, expected in pin["files"].items():
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or not name.startswith(namespace) or path.suffix != ".lean":
            raise ValueError("unexpected specification path: " + name)
        if not re.fullmatch(r"[0-9a-f]{64}", expected):
            raise ValueError("invalid specification digest: " + name)
        target = cache / path
        if target.exists():
            data = target.read_bytes()
        elif offline:
            raise ValueError("missing cached specification: " + name)
        else:
            url = "https://raw.githubusercontent.com/" + repository + "/" + pin["revision"] + "/" + name
            data = download(url)
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError("specification source hash mismatch: " + name)
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            target.write_bytes(data)
    print("Verified", len(pin["files"]), "unchanged", repository, "modules at", pin["revision"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    prepare(args.offline)
