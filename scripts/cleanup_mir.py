"""Project normal and cleanup edges of pinned dev MIR onto named locations.

Rust drop elaboration supplies the order, including exits via Result::Err and
loop backedges. Keep the unwind projection separate because unguarded manual
buffers have no implicit destructor. Unknown moves fail closed.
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
        r"key_gen\(": "sk_prf", r"signing::.*::from_seed\(": "sk_prf",
        r"sign_with_limit\(": "sk_prf", r"signing::.*::sign\(": "sk_prf",
        r"v160::.*::sign_parallel\(": "sk_prf", r"randomizer\(": "input",
        r"sign_prepared\(": "serialized",
    },
}

# Explicit normal-path wipes of arrays, including field zero of FixedBytes.
ARRAYS = {"sk_prf": 32, "input": 112, "serialized": 6772}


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
        if name in ARRAYS:
            width = ARRAYS[name]
            expected = f"[u8; {width}]" if name == "input" else f"alloy_primitives::FixedBytes<{width}>"
            if kind != expected:
                raise ValueError(f"unexpected array owner for {name}: {kind}")
            if name == "sk_prf":
                pair, = re.findall(r"(_\d+) = expand_key\(", body)
                if f"_{n} = copy ({pair}.1: {kind});" not in body:
                    raise ValueError("wrong expanded PRF slot: " + head)
            slots[int(n)] = name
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
            elif name == "serialized" and line.endswith(f" = copy _{n};"):
                # Copying into the successful Result intentionally publishes these bytes.
                tmp = line.split()[0]
                if lines[:2] != [line, f"_0 = Result::<FixedBytes<6772>, SignError>::Ok(move {tmp});"]:
                    raise ValueError("unexpected serialized copy")
                yield ("publish", n)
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
            else:
                if re.search(rf"\b_{n}\b", line):
                    yield ("access", n)
                if name in ARRAYS:
                    ty = f"[u8; {ARRAYS[name]}]"
                    place = f"_{n}" if name == "input" else f"(_{n}.0: {ty})"
                    if line.endswith(f" = &mut {place};") and line == lines[-2] and (
                            f" = <{ty} as Zeroize>::zeroize(move {line.split()[0]}) -> " in lines[-1]):
                        yield ("wipe", n)
                        yield ("retire", n)
                    continue
                borrow = re.fullmatch(rf"(_\d+) = &mut _{n};", line)
                if borrow and re.search(rf" as Zeroize>::zeroize\(move {borrow[1]}\)", lines[-1]):
                    yield ("wipe", n)
                    yield ("retire", n)


def draw_slot(body, blocks, slots):
    """Trace the signing RNG's mutable slice back through its unique producers."""
    draw = [n for n, name in slots.items() if name in ("random", "entropy")]
    if not draw:
        return None
    owner, = draw
    rng, = re.findall(r"debug rng => _(\d+);", body)
    pc, = [i for i, lines in blocks.items() if "::try_fill_bytes(" in lines[-1]]
    start = pc
    alias, = re.findall(rf" = <R as TryRng>::try_fill_bytes\(copy _{rng}, copy _(\d+)\)", blocks[pc][-1])
    aliases = [int(alias)]
    while True:
        # Only straight-line borrow chains with no intervening statements.
        if len(blocks[pc]) != 1:
            raise ValueError("unexpected signing RNG slice")
        pc, = [i for i, lines in blocks.items() if re.search(rf"\bbb{pc}\b", lines[-1])]
        lines = blocks[pc]
        producer = lines[-1].split(" -> ")[0]
        borrow = re.fullmatch(rf"_{alias} = <Zeroizing<.+> as (?:DerefMut|AsMut<\[u8\]>)>"
                              r"::(?:deref_mut|as_mut)\(move _(\d+)\)", producer)
        if borrow:
            if lines[:-1] != [f"_{borrow[1]} = &mut _{owner};"]:
                raise ValueError("wrong signing RNG owner")
            return start, owner, [int(borrow[1]), *reversed(aliases)]
        view = re.fullmatch(rf"_{alias} = (?:<\[u8; 32\] as IndexMut<RangeFull>>::index_mut"
                            r"\(copy _(\d+), const RangeFull\)|hybrid_array::Array::<.+>::as_mut_slice"
                            r"\(copy _(\d+)\))", producer)
        if not view or len(aliases) != 1:
            raise ValueError("unexpected signing RNG conversion")
        alias = view[1] or view[2]
        aliases.append(int(alias))


def cleanup_path(pc, cleanup, flags, guards):
    """Follow a single first-panic path. A second panic terminates the process."""
    path, drops = [], []
    while pc is not None:
        if pc in path or pc not in cleanup:
            raise ValueError("missing or cyclic cleanup block")
        path.append(pc)
        term = cleanup[pc]
        if term == "resume;":
            break
        drop = re.fullmatch(r"drop\(_(\d+)\) -> \[return: bb(\d+), unwind terminate\(cleanup\)\];", term)
        if drop:
            if int(drop[1]) in guards:
                drops.append(int(drop[1]))
            pc = drop[2]
            continue
        switch = re.fullmatch(r"switchInt\(copy _(\d+)\) -> \[0: bb(\d+), otherwise: bb(\d+)\];", term)
        if not switch or switch[1] not in flags:
            raise ValueError("unsupported cleanup terminator: " + term)
        pc = switch[3] if flags[switch[1]] else switch[2]
    return path, drops


def project(head, body, inventory):
    slots = locations(head, body, inventory)
    guards = {n for n, name in slots.items() if name not in ("bytes", "point", "lanes")
              and name not in ARRAYS
              and not (name == "product" and head.startswith("arithmetic::"))}
    blocks, cleanup = {}, {}
    for pc, exceptional, block in re.findall(r"^    bb(\d+)( \(cleanup\))?: \{\n(.*?)^    \}", body, re.M | re.S):
        lines = [s.strip() for s in block.strip().splitlines()]
        if exceptional:
            cleanup[pc], = lines
        else:
            blocks[pc] = lines
    draw = draw_slot(body, blocks, slots)
    flag_ids = {n for term in cleanup.values() for n in re.findall(r"switchInt\(copy _(\d+)\)", term)}
    transitions = {}
    for pc, lines in blocks.items():
        term = lines[-1]
        succ = re.findall(r"\bbb(\d+)\b", term.split("unwind")[0])
        if " -> [" in term and "unwind" not in term and not term.startswith("switchInt("):
            raise ValueError("missing MIR unwind action: " + term)
        if not succ and term not in ("return;", "unreachable;") and "unwind" not in term:
            raise ValueError("unknown MIR terminator: " + term)
        flags = {}
        for line in lines:
            if any(re.search(rf"\b_{n}\b", line) for n in flag_ids):
                flag = re.fullmatch(r"_(\d+) = const (true|false);", line)
                if not flag:
                    raise ValueError("unrecognized drop flag: " + line)
                flags[flag[1]] = flag[2] == "true"
        transitions[pc] = list(events(lines, slots)), succ, flags

    # Infer before/after annotations only. Lean checks every observed transition
    # and all finite concatenations, even across repeated visits to a block.
    # Retain normal lifetimes for the single explicitly cleared v160 array
    # in each frame. Repeated accesses in the layer loop do not change it.
    work = [("0", (), (), (), "normal")]
    returns = set()
    unwind = []
    seen, edges, acquired = set(), set(), set()
    while work:
        item = work.pop()
        if item in seen:
            continue
        seen.add(item)
        pc, before, state, history, outcome = item
        ops, succ, changes = transitions[pc]
        flags = dict(state) | changes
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
            elif op[0] in ("retire", "pop", "transfer", "publish"):
                stack.remove(op[1])
            elif op[0] == "finish" and stack:
                raise ValueError(f"return with live owners {stack} in {head}")
        after = tuple(stack)
        if ops:
            edges.add((before, tuple(ops), after))
        if inventory in ARRAYS:
            history += tuple(op for op in ops if op[0] != "access")
            if len(history) > 4:
                raise ValueError("unexpected repeated array lifetime: " + head)
            if inventory == "serialized":
                for line in blocks[pc]:
                    if line.startswith("_0 = "):
                        if outcome != "normal":
                            raise ValueError("overwritten signing result")
                        if "::from_residual(" in line:
                            outcome = "randomizer"
                        elif "::Err(" in line:
                            outcome = "counter"
                        elif "::Ok(" in line:
                            outcome = "success"
                        else:
                            raise ValueError("unknown signing result: " + line)
            if ("finish",) in ops:
                returns.add((outcome, history))
        work.extend((s, after, tuple(sorted(flags.items())), history, outcome) for s in succ)
        term = blocks[pc][-1]
        if not guards or "unwind" not in term:
            continue
        drop = re.match(r"drop\(_(\d+)\)", term)
        if drop and int(drop[1]) in guards:
            continue  # The modeled wipe/destructor contract is non-panicking.
        target = re.search(r"unwind(?:: bb(\d+)| continue)\];$", term)
        if not target:
            raise ValueError("unsupported unwind edge: " + term)
        # A call writes its destination only on the normal successor. Moves
        # of arguments and all earlier statements already took effect.
        dest = re.match(r"_(\d+) = ", term)
        pending = int(dest[1]) if dest and int(dest[1]) in guards else None
        live = [n for n in stack if n in guards and n != pending]
        path, drops = cleanup_path(target[1], cleanup, flags, guards)
        slot = draw[1] if draw and pc == draw[0] else None
        unwind.append(dict(pc=pc, flags=flags, path=path, live=live, drops=drops,
                           pending=pending, draw=slot))
    if guards and not unwind:
        raise ValueError("missing unwind edges: " + head)
    if draw and not any(e["draw"] is not None for e in unwind):
        raise ValueError("missing signing RNG unwind")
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
        if name == "serialized":
            layout[n] = "pendingSignature"
    return {"function": head, "layout": layout, "locations": slots, "unwind": unwind,
            "returns": sorted(returns),
            "draw_aliases": draw[2] if draw else [],
            "edges": sorted(edges), "states": len(seen)}


def extract(crate, mir):
    methods = re.findall(r"^fn ([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    graphs = []
    for pattern, inventory in TRACK[crate].items():
        [(head, body)] = [(h, b) for h, b in methods if re.match(pattern, h)]
        graphs.append(project(head, body, inventory))
    if crate == "sphincs" and mir.count(" = expand_key(") != sum(
            inventory == "sk_prf" for inventory in TRACK[crate].values()):
        raise ValueError("untracked key expansion")
    return graphs


def unwind_mutants(mir):
    """Preserve the successful path while corrupting actual ML-DSA cleanup."""
    [(head, body)] = re.findall(r"^fn ([^\n]+::sign_randomized_into\([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    owner, = re.findall(r"debug random => _(\d+);", body)
    borrow = f" = &mut _{owner};"
    if body.count(borrow) != 1:
        raise ValueError("missing draw borrow")
    try:
        project(head, body.replace(borrow, " = &mut _0;"), "random")
    except ValueError as error:
        if str(error) != "wrong signing RNG owner":
            raise
    else:
        raise ValueError("accepted wrong RNG owner")
    skipped, count = re.subn(r"(::try_fill_bytes\([^\n]+)unwind: bb\d+", r"\1unwind continue", body)
    if count != 1:
        raise ValueError("missing RNG unwind edge")
    yield "SkippedDrawDrop", project(head, skipped, "random")

    # The inner w owns the array until the move out of the nested scope.
    # Clearing its drop flag too early loses it if y_ntt construction panics.
    [(head, body)] = re.findall(r"^fn (algorithm::[^\n]+::sign\([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    flag, = re.findall(r"_(\d+) = const false;\n        _\d+ = move _\d+;\n        drop\(_\d+\)", body)
    site = f"_{flag} = const true;"
    if body.count(site) != 1:
        raise ValueError("missing w drop flag")
    yield "LostOwner", project(head, body.replace(site, f"_{flag} = const false;"),
                               TRACK["ml-dsa"][r"algorithm::.*::sign\("])


def reject_early_return(mir):
    """Exercise the normal-edge traversal without changing a source pin."""
    [(head, body)] = re.findall(r"^fn (sign_digest\([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    changed, count = re.subn(r"_[0-9]+ = <Point<N> as Zeroize>::zeroize\([^\n]+", "return;", body)
    if count != 1:
        raise ValueError("missing point wipe")
    reject_live_return(head, changed, TRACK["ecdsa"][r"sign_digest\("])


def reject_counter_bypass(mir):
    """Keep the wipe and the original Err, but jump directly to that Err."""
    [(head, body)] = re.findall(r"^fn (sign_prepared\([^\n]+) \{\n(.*?)^\}", mir, re.M | re.S)
    [(wipe, error)] = re.findall(
        r"^    (bb\d+): \{\n        _\d+ = &mut \(_\d+\.0: \[u8; 6772\]\);\n"
        r"        _\d+ = <\[u8; 6772\] as Zeroize>::zeroize\(move _\d+\) -> \[return: (bb\d+),",
        body, re.M)
    site = f"otherwise: {wipe}];"
    if body.count(site) != 1:
        raise ValueError("missing counter cleanup branch")
    reject_live_return(head, body.replace(site, f"otherwise: {error}];"), "serialized")


def reject_live_return(head, changed, inventory):
    try:
        project(head, changed, inventory)
    except ValueError as error:
        if str(error).startswith("return with live owners"):
            return
        raise
    raise ValueError("accepted return before cleanup: " + head)
