"""Check the straight-line DSA trait implementations emitted by rustc 1.97.1."""

import re

# Public marker -> (scheme, required proof in this checkout).
PARAMETERS = {
    "MlDsa44": ("MlDsa44", True),
    "MlDsa65": ("MlDsa65", True),
    "Shake256s": ("SlhDsaShake256s", True),
    "Shake256f": ("SlhDsaShake256f", True),
    "Shake128s": ("SlhDsaShake128s", True),
}

def translate(method, receiver, promoted, body):
    """Accept only a tag or a single call returning directly to the caller."""
    code = " ".join(body[body.index("bb0:"):].split())
    if method == "scheme":
        tag = re.fullmatch(r"bb0: \{ _0 = Scheme::(\w+); return; \}", code)
        if not tag or tag[1] not in {name for name, _ in PARAMETERS.values()}:
            raise ValueError(code)
        return "." + tag[1]

    # The only allowed promoted constant is a reference to a zero-length array.
    prelude = ""
    if method == "verifying_key":
        call, args, lean = method, "copy _1", "key"
    else:
        if method == "sign":
            n, args, lean = 3, "copy _1, copy _2, move _3", "fun sk msg => sign sk msg []"
        elif method == "verify":
            n, args = 4, "copy _1, copy _2, move _4, copy _3"
            lean = "fun vk msg raw => verify vk msg [] raw"
        else:
            raise ValueError(method)
        call = method + "_with_context"
        if f"let _{n + 1}: &[u8; 0];" not in body:
            raise ValueError("expected empty context")
        prelude = (
            f"_{n + 1} = const {promoted}; "
            f"_{n} = copy _{n + 1} as &[u8] (PointerCoercion(Unsize, Implicit)); "
        )
    expected = (
        f"bb0: {{ {prelude}_0 = {receiver}::{call}({args}) -> "
        "[return: bb1, unwind continue]; } bb1: { return; }"
    )
    if code != expected:
        raise ValueError(f"unexpected {method} MIR: {code}")
    return lean


def bindings(mir):
    rows = {name: {} for name, _ in PARAMETERS.values()}
    for header, body in re.findall(r"^fn dsa::(.*?)\n(.*?)^}", mir, re.M | re.S):
        match = re.fullmatch(
            r"<impl at [^>]+>::(\w+)\(_1: &(lean_\w+_dsa)::(SigningKey|VerifyingKey)"
            r"<(.*?)>(?:, _2: &\[u8\](?:, _3: &\[u8\])?)?\) -> .+ \{", header)
        if not match:
            raise ValueError(header)
        method, crate, key, param = match.groups()
        scheme, _ = PARAMETERS[param]
        family = "lean_ml_dsa" if scheme.startswith("Ml") else "lean_slh_dsa"
        if crate != family:
            raise ValueError(header)
        row = rows[scheme]
        field = method
        if method == "scheme":
            field = "signerScheme" if key == "SigningKey" else "verifierScheme"
        elif (key == "VerifyingKey") != (method == "verify"):
            raise ValueError(header)
        if field in row:
            raise ValueError(f"duplicate method {header}")
        trait = "Signer" if key == "SigningKey" else "Verifier"
        full = f"{crate}::{param}"
        promoted = f"dsa::<impl traits::{trait} for {crate}::{key}<{full}>>::{method}::promoted[0]"
        row[field] = translate(method, f"{crate}::{key}::<{param}>", promoted, body)
        if method == "scheme" and row[field] != "." + scheme:
            raise ValueError(f"wrong scheme for {param}")

    result = """module
public import Dsa.Traits
@[expose] public section
namespace Dsa.Rust
open LeanCrypto
variable {S V E : Type} {w : Nat} (key : S → V)
  (sign : S → Bytes → Bytes → Except E (Field w))
  (verify : V → Bytes → Bytes → Bytes → Bool)
"""
    for name, row in rows.items():
        missing = {"signerScheme", "verifierScheme", "verifying_key", "sign", "verify"} - row.keys()
        if missing:
            raise ValueError(f"missing {name} methods: {sorted(missing)}")
        result += f"""
def {name} : Methods S V E w where
  signerScheme := {row['signerScheme']}
  verifierScheme := {row['verifierScheme']}
  verifyingKey := {row['verifying_key']}
  sign := {row['sign']}
  verify := {row['verify']}
"""
    return result + "\nend Dsa.Rust\n"
