"""Project normal edges of pinned dev MIR onto the named cleanup locations.

Rust drop elaboration supplies the order, including exits via Result::Err and
loop backedges. The projection ignores unwind blocks, untracked values and
instructions that do not change ownership. Unknown moves fail closed.
"""
import re
from collections import Counter

# Match exactly one monomorphic path or generic definition per entry. The
# multiplicities distinguish both cs temporaries and the two locations of w.
TRACK = {
    "ml-dsa": {
        r"algorithm::.*::from_seed\(": "expanded secret t",
        r"algorithm::.*::sign\(": "mask_seed z w w y_ntt packed trial_challenge c_ntt cs cs hints ct0",
        r".*::sample_eta\(": "reader block",
        r".*::sample_mask\(": "packed pending",
        r".*::challenge\(": "reader",
        r".*::sign_randomized_into\(": "random",
    },
    "slh-dsa": {
        r".*::from_bytes_checked\(": "key",
        r".*::randomized_into\(": "random",
        r".*::group\(_1: &Leaves": "values value",
        r".*::wots_leaf\(": "values",
        r".*::short_hashes\(": "lanes",
    },
    "ecdsa": {
        r"random_scalar\(": "bytes candidate",
        r"sign_digest\(": "e d nonce point inverse product sum",
        **{f"{curve}::.*::{method}": slots for curve in ("p384", "p521") for method, slots in [
            (r"from_slice\(.*SigningKey", "scalar"),
            (r"from_scalar\(", "scalar point"),
            (r"sign_prehash_with_rng\(", "entropy private nonce_bytes"),
        ]},
        r"arithmetic::.*::mul\(": "product",
        r"arithmetic::.*::square\(": "product",
        r"compress\(": "w v t",
        r".*::finalize_into\(_1: sha2::Sha384": "self",
        r".*::finalize_into\(_1: sha2::Sha512": "self",
    },
    "shake": {r"permute\(": "columns work", r".*::finalize_xof\(": "self"},
    "sphincs": {
        r"expand_key\(": "secrets", r"top_root\(": "reader",
        r"build_tree\(": "kind", r"sign_batch\(": "readers", r"public_leaf\(": "secrets", r"wots::sign\(": "secrets",
    },
}


def locations(head, body, inventory):
    types = dict(re.findall(r"let (?:mut )?_(\d+): (.+);", body))
    types.update(re.findall(r"_(\d+): ([^,)]*)", head.split(") -> ")[0]))
    slots = {}
    for name, n in re.findall(r"debug (\w+) => _(\d+);", body):
        if name not in inventory.split():
            continue
        # from_scalar shadows the projective point with a public affine one.
        if name == "point" and not re.search(rf"_{n} = Curve::.*::mul_generator\(", body):
            continue
        kind = types[n]
        if kind.startswith('&'):
            continue
        if name == "kind":
            expected = ("TreeKind", "v160::tree::TreeKind")
        elif name == "product" and head.startswith("arithmetic::"):
            expected = "[u64; 20]"
        elif name == "lanes":
            expected = "[u64; "
        elif name == "point":
            expected = "point::Point<"
        elif name == "bytes":
            expected = "[u8; 72]"
        elif name == "key":
            expected = "SigningKey<"
        elif name == "self":
            expected = ("Shake<", "sha2::Sha")
        elif name in ("reader", "readers", "secrets"):
            expected = ("lean_shake::ShakeReader<", "v160::hash::SecretReader", "[v160::hash::SecretReader;")
        elif name in ("e", "d", "nonce", "inverse", "product", "sum", "candidate", "scalar"):
            expected = ("api::Secret<", "Secret<")
        else:
            expected = "zeroize::Zeroizing<"
        if not kind.startswith(expected):
            raise ValueError(f"unexpected owner type for {name}: {kind}")
        slots[int(n)] = name
    if Counter(slots.values()) != Counter(inventory.split()):
        raise ValueError(f"changed cleanup locations {head}: {slots}")
    return slots


def transferred(name, to, lines):
    """Recognize only the owned return or the handoff to from_scalar."""
    if name == "candidate":
        return to == 0
    if name == "key":
        return any(line.startswith("_0 = Result::<SigningKey<P>,") and
                   line.endswith(f"::Ok(move _{to});") for line in lines)
    if name == "scalar":
        return any(f"::SigningKey {{ scalar: move _{to}," in line or
                   f"::SigningKey::from_scalar(move _{to})" in line for line in lines)
    if name == "secret":
        return any(f"{{ secret: move _{to} }};" in line for line in lines)
    return False


def events(lines, slots):
    for line in lines:
        if line == "return;":
            yield ("finish",)
        for n, name in slots.items():
            if line.startswith(f"drop(_{n})"):
                yield ("wipe", n)
                yield ("pop", n)
            elif line.startswith(f"_{n} = "):
                src = re.fullmatch(rf"_{n} = move _(\d+);", line)
                if src and int(src[1]) in slots:
                    continue  # handled at the source of the move
                yield ("own", n)
            elif re.search(rf"\bmove _{n}\b", line):
                dest = re.fullmatch(rf"_(\d+) = move _{n};", line)
                if not dest:
                    raise ValueError("unrecognized move: " + line)
                to = int(dest[1])
                if name == "w" and slots.get(to) == "w":
                    yield ("relocate", n, to)
                elif to not in slots and transferred(name, to, lines):
                    yield ("transfer", n)
                else:
                    raise ValueError("unrecognized ownership transfer: " + line)
            elif name in ("bytes", "point", "product", "lanes"):
                if re.search(rf"\b_{n}\b", line):
                    yield ("access", n)
                borrow = re.fullmatch(rf"(_\d+) = &mut _{n};", line)
                if borrow and re.search(rf" as Zeroize>::zeroize\(move {borrow[1]}\)", lines[-1]):
                    yield ("wipe", n)
                    yield ("retire", n)


def project(head, body, inventory):
    slots = locations(head, body, inventory)
    blocks = {}
    for pc, block in re.findall(r"^    bb(\d+): \{\n(.*?)^    \}", body, re.M | re.S):
        lines = [s.strip() for s in block.strip().splitlines()]
        term = lines[-1]
        succ = re.findall(r"\bbb(\d+)\b", term.split("unwind")[0])
        if not succ and term not in ("return;", "unreachable;") and "unwind" not in term:
            raise ValueError("unknown MIR terminator: " + term)
        blocks[pc] = list(events(lines, slots)), succ

    # Infer before/after annotations only. Lean checks every observed transition
    # and all finite concatenations, even across repeated visits to a block.
    work = [("0", ())]
    seen, edges, acquired = set(), set(), set()
    while work:
        pc, before = work.pop()
        if (pc, before) in seen:
            continue
        seen.add((pc, before))
        ops, succ = blocks[pc]
        stack = list(before)
        if pc == "0":
            ops = [*(("own", n) for n in slots if f"_{n}: " in head), *ops]
        for op in ops:
            if op[0] == "own":
                if op[1] in stack:
                    raise ValueError("live owner overwritten: " + head)
                stack.insert(0, op[1])
                acquired.add(op[1])
            elif op[0] == "relocate":
                stack[stack.index(op[1])] = op[2]
                acquired.add(op[2])
            elif op[0] in ("retire", "pop", "transfer"):
                stack.remove(op[1])
            elif op[0] == "finish" and stack:
                raise ValueError(f"return with live owners {stack} in {head}")
        after = tuple(stack)
        if ops:
            edges.add((before, tuple(ops), after))
        work.extend((s, after) for s in succ)
    if acquired != set(slots) or not any(("finish",) in ops for _, ops, _ in edges):
        raise ValueError("incomplete cleanup graph: " + head)
    layout = {}
    debug = {int(n): name for name, n in re.findall(r"debug (\w+) => _(\d+);", body)}
    for arg in re.findall(r"_(\d+): &", head):
        n = int(arg)
        name = debug.get(n)
        if name in ("public", "public_key", "top"):
            layout[n] = "cache"
        elif name in ("output", "signature", "selected", "openings"):
            layout[n] = "signature"
        else:
            layout[n] = "borrowed"
    for n, name in slots.items():
        if n in layout:
            raise ValueError("tracked a reference as an owner: " + head)
        layout[n] = "secret" if name in ("secret", "key", "candidate", "scalar", "self") else "scratch"
    return {"function": head, "layout": layout, "locations": slots,
            "edges": sorted(edges), "states": len(seen)}


def extract(crate, mir):
    methods = re.findall(r"^fn ([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    graphs = []
    for pattern, inventory in TRACK[crate].items():
        [(head, body)] = [(h, b) for h, b in methods if re.match(pattern, h)]
        graphs.append(project(head, body, inventory))
    return graphs


def reject_early_return(mir):
    """Exercise the normal-edge traversal without changing a source pin."""
    [(head, body)] = re.findall(r"^fn (sign_digest\([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    changed, count = re.subn(r"_[0-9]+ = <Point<N> as Zeroize>::zeroize\([^\n]+", "return;", body)
    if count != 1:
        raise ValueError("missing point wipe")
    try:
        project(head, changed, TRACK["ecdsa"][r"sign_digest\("])
    except ValueError as error:
        if str(error).startswith("return with live owners"):
            return
        raise
    raise ValueError("accepted return before point cleanup")
