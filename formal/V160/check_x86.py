#!/usr/bin/env python3
"""Lower the four fallback LLBC schedules and check each against the 160-v1 reference.

This is a source-specific translation of the divergent control flow, not a
whole-crate Aeneas translation. The input is the untouched Charon output.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("search", HERE / "check_search.py")
search = importlib.util.module_from_spec(spec)
spec.loader.exec_module(search)
scalar = search.scalar
sha = scalar.sha
FORMAL = HERE.parent
sys.path.insert(0, str(FORMAL.parent / "scripts"))
from check_lean_library import record_bindings

X86 = ("sse2", "avx2", "sse2-asm", "avx2-asm")

# Paths use Charon's local calls in program order (including both arms).
# The digits are break depths. An optional third field names the audited
# projection of this body. A call sequence alone earns no coverage.
PATHS = {
    "verify": ("", "recover_root"),
    "verifier::recover_root": ("", "new take message_digest digest_index new set_tree recover_fors "
                             "recover_layer recover_layer recover_layer is_empty"),
    "verifier::recover_layer": ("", "set_tree recover_wots set_domain climb"),
    "signing::key_gen": ("", "expand_key new set_tree build_xmss top_root"),
    "signing::impl::from_seed": ("", "expand_key build_top"),
    "signing::impl::sign": ("", "expand_key randomizer sign_prepared"),
    "signing::sign": ("", "sign_with_limit"),
    "signing::sign_with_limit": ("", "expand_key build_top randomizer sign_prepared"),
    "signing::sign_prepared": ("0", "new find_randomizer set_tree sign set_tree sign path build_xmss write_nodes"),
    "signing::find_randomizer": ("0110", "new digests digest_index message_digest digest_index next_randomizer",
                                "find_randomizer"),
    "hash::search::impl::digests": ("0", "permute"),
    "hash::search::impl::encode_batch": ("", "hash"),
    "fors::recover_trees": ("0000", "take recover_batch append_nodes leaf_position set_position take hash_node climb",
                            "recover_fors"),
    "fors::recover_batch": ("0", "set_positions hash_nodes set_positions hash_parents", "recover_fors"),
    "fors::sign_batch": ("0000", "set_domain set_domain set_positions hash_nodes set_positions hash_parents",
                         "sign_fors"),
    "fors::sign": ("00", "set_domain accumulator sign_batch append_nodes set_domain set_position secrets "
                   "build_tree write_nodes truncate"),
    "wots::sign": ("0", "set_domain find_encoding chain_secrets take walk_chain"),
    "wots::find_encoding": ("0110", "encode_batch codeword encode codeword", "find_encoding"),
    "wots::recover_wots": ("", "set_domain take encode codeword set_domain accumulator set_domain recover_chains truncate"),
    "wots::recover_chains": ("", "read_window recover_window append_nodes", "recover_wots"),
    "wots::read_window": ("0", "take", "recover_wots"),
    "wots::recover_window": ("000", "recover_group set_position hash_node", "recover_window"),
    "wots::recover_group": ("00", "set_position hash_nodes", "recover_group"),
    "hash::impl::set_positions": ("0", "set_position"),
    "hash::impl::hash_nodes": ("0", "node_input hash", "hash_nodes"),
    "hash::impl::hash_parents": ("0", "parent_input hash", "hash_parents"),
    "hash::append_nodes": ("0", "", "batch_order"),
    "hash::batch::hash": ("", "permute"),
    "hash::batch::permute": ("0", "round_once round_once round_once"),
    "tree::build_xmss": ("", "build_tree"),
    "tree::build_tree": ("", "build_subtree"),
    "tree::build_subtree": ("", "tree_leaf build_subtree build_subtree tree_parent"),
    "tree::tree_leaf": ("", "take set_domain set_position hash_node public_leaf"),
}


def fields(term, key):
    if isinstance(term, dict):
        if key in term:
            yield term[key]
        term = term.values()
    elif not isinstance(term, list):
        return
    for item in term:
        yield from fields(item, key)


def name_of(fn):
    return "::".join(part.get("Ident", ["impl"])[0] for part in fn["item_meta"]["name"])


def exits(block, names, path=()):
    """A hit constructs Some(tuple) in the return slot before leaving both loops."""
    writes = []
    for statement in block["statements"]:
        action = statement["kind"]
        if not isinstance(action, dict):
            continue
        if "Assign" in action:
            writes.append(action["Assign"])
        elif "Loop" in action:
            yield from exits(action["Loop"], names, (*path, "loop"))
        elif "Switch" in action:
            for i, branch in enumerate(action["Switch"]["branches"]):
                yield from exits(branch, names, (*path, i))
        elif action.get("Break") == 1:
            pair, ret = writes[-2:]
            out, value = list(fields(ret, "Local"))
            slots = list(fields(pair, "Local"))
            if out != 0 or value != slots[0] or ret[1]["Aggregate"][0]["Adt"][1] != 1:
                raise ValueError("unexpected return before outer exit")
            # Resolve the copies into the tuple, including the counter's u32 cast.
            for write in reversed(writes[:-2]):
                dst, src = list(fields(write, "Local"))
                if dst in slots and names[dst] is None:
                    slots[slots.index(dst)] = src
            yield path, [names[i] for i in slots[1:]]


def binding(path, source, projection):
    """Resolve the actual Charon body, including alternative cfg definitions."""
    module, *_, method = path.split("::")
    file = "wots/core.rs" if module == "wots" else module + ".rs"
    text = " ".join((search.SRC / file).read_text(encoding="utf-8").split())
    if not source or text.count(source) != 1:
        raise ValueError("ambiguous x86 source: " + path)
    # Some spans start at the body rather than the function declaration.
    names = re.findall(r"\bfn (\w+)", text[:text.index(source) + len(source)])
    if not names or names[-1] != method:
        raise ValueError("unexpected x86 source: " + path)
    ordinal = names.count(method)
    name = method if ordinal == 1 else f"{method}#{ordinal}"
    return ("sphincs/src/" + file, name, "V160.X86." + projection)


def lower(llbc, variant):
    """Read control transfers and selected calls directly from structured LLBC."""
    target, = llbc["target_information"]
    platform = target["value"]
    if (llbc["preset"] != "Aeneas" or target["key"] != "x86_64-unknown-linux-gnu" or
            platform["arch"] != "X86_64" or platform["target_pointer_size"] != 8 or not platform["is_little_endian"]):
        raise ValueError("wrong fallback target")
    prefix = "lean_sphincs::v160::"
    fs = llbc["fun_decls"]
    local = [f for f in fs if f and f["item_meta"]["is_local"]]
    if any(not f["body"] or f["item_meta"]["has_errors"] for f in local):
        raise ValueError("missing or erroneous local body")
    entries = {name_of(f).removeprefix(prefix): f for f in local if name_of(f).startswith(prefix)}
    packed = "hash::impl::chain_ends" in entries
    paths = PATHS.copy()
    common = "set_domain accumulator chain_secrets take "
    if packed:
        paths["hash::impl::chain_ends"] = ("00", "hash", "chain_ends")
        paths["wots::public_leaf"] = ("00", common + "chain_ends append_nodes truncate", "public_leaf")
    else:
        paths["wots::public_leaf"] = ("0000", common + "set_position hash_nodes append_nodes truncate",
                                      "public_leaf")
    receipts = {}
    for path, (depths, calls, *_) in paths.items():
        fn = entries[path]
        body = fn["body"]["Structured"]["body"]
        actual = []
        for index in fields(body, "Fun"):
            if isinstance(index, int) and fs[index] and name_of(fs[index]).startswith(prefix):
                method = name_of(fs[index]).split("::")[-1]
                if method != "impl":
                    actual.append(method)
        jumps = list(fields(body, "Break"))
        if jumps != list(map(int, depths)) or actual != calls.split():
            raise ValueError(f"unexpected {path} schedule: {jumps} {actual}")
        receipts[path] = {"calls": actual, "breaks": jumps,
                          "body": sha(json.dumps(body, sort_keys=True).encode())}

    # Both the inner hit and the scalar suffix leave two loops. The call
    # sequence alone would also accept exiting at the wrong branch.
    for method, batch, tail in (
        ("signing::find_randomizer", ["candidate", "digest", "index"], ["rho", "digest", "index"]),
        ("wots::find_encoding", ["counter", "digits"], ["counter", "digits"]),
    ):
        body = entries[method]["body"]["Structured"]
        names = [slot["name"] for slot in body["locals"]["locals"]]
        hits = list(exits(body["body"], names))
        if hits != [(("loop", 0, "loop", 0), batch), (("loop", 1, "loop", 0, 0), tail)]:
            raise ValueError("wrong nested search exit: " + method)
        receipts[method]["returns"] = hits

    def source(path):
        return " ".join(entries[path]["item_meta"]["source_text"].split())

    width, = re.findall(r"WIDTH: usize = (\d+);", source("hash::batch::WIDTH"))
    parent = entries["hash::impl::hash_parents"]["body"]["Structured"]["body"]
    compare, = [op for op, *_ in fields(parent, "BinaryOp") if op in ("Ne", "Eq")]
    append = entries["hash::append_nodes"]["body"]["Structured"]["body"]
    ops = [op if isinstance(op, str) else next(iter(op)) for op, *_ in fields(append, "BinaryOp")]
    if ops not in (["Lt", "Add"], ["Lt", "Sub", "Sub", "Add"]):
        raise ValueError("unexpected append loop")
    reverse = "Sub" in ops
    index = "N - 1 - i" if reverse else "i"
    if f"hasher.update(nodes[{index}]);" not in source("hash::append_nodes"):
        raise ValueError("lane order differs")
    for method, site in (
        ("hash::impl::hash_nodes", "inputs[lane] = *addresses[lane].node_input(&values[lane].0)"),
        ("hash::impl::hash_parents", "inputs[lane] = *addresses[lane].parent_input( "
         "&values[lane], &siblings[lane].0, positions[lane] & 1"),
        ("hash::impl::set_positions", "addresses[lane].set_position(height, positions[lane])"),
        ("hash::batch::hash", "u64::from_le_bytes(inputs[input].as_chunks::<8>().0[i])"),
        ("hash::batch::hash", "bytes[index] = inputs[lane][N / 8 * 8 + index]"),
        ("hash::batch::hash", "bytes[..8].copy_from_slice(&low[i].to_le_bytes()); "
         "bytes[8..16].copy_from_slice(&high[i].to_le_bytes());"),
        ("hash::batch::hash", "bytes[16..].copy_from_slice(&tail[i].to_le_bytes()[..NODE_BYTES - 16])"),
        ("hash::search::impl::digests", "u64::from_le_bytes(prefixes[lane].as_chunks::<8>().0[i])"),
        ("hash::search::impl::digests", "*bytes = word.to_array()[lane].to_le_bytes()"),
        ("wots::recover_group", "addresses[lane].set_position(chains[lane] as u32, u32::from(steps[lane]))"),
        ("wots::recover_group", "core::array::from_fn(|lane| nodes[chains[lane]])"),
        ("wots::recover_group", "nodes[chains[lane]] = next[lane]"),
        ("wots::read_window", "while lane < WOTS_CHAINS { nodes[lane] = Node::new(*reader.take()?); lane += 1; }"),
        ("wots::recover_chains", "let nodes = read_window(reader)?; "
         "let nodes = recover_window(address, &mut addresses, digits, nodes); "
         "super::hash::append_nodes(ends, &nodes);"),
        ("wots::recover_window", "chains[count] = chain; steps[count] = step; count += 1;"),
        ("wots::recover_window", "if count == VERIFY_BATCH_WIDTH { recover_group(addresses, &mut nodes, chains, steps);"),
        ("wots::public_leaf", "values[lane] = Node::new(secrets.take())"),
        ("wots::recover_window", "if !can_carry || step + 1 == CHAIN_END"),
        ("fors::sign_batch", "((first + lane) as u32) << FORS_HEIGHT"),
        ("fors::sign_batch", "if positions[lane] == targets[lane] { "
         "openings[lane][..NODE_BYTES].copy_from_slice(secret.as_slice())"),
        ("fors::sign_batch", "if target & 1 == 0 { nodes[lane] } else { left[lane] }"),
        ("fors::sign_batch", "openings[lane][offset..offset + NODE_BYTES].copy_from_slice(sibling.as_slice())"),
        ("fors::recover_batch", "Node::new(openings[lane].as_chunks::<NODE_BYTES>().0[level as usize])"),
        ("fors::sign_batch", "while height < FORS_HEIGHT && positions[0] & 1 == 1"),
        ("fors::sign", "for group in openings.as_chunks_mut::<WIDTH>().0"),
        ("fors::recover_trees", "if FORS_TREES - tree_index < VERIFY_BATCH_WIDTH"),
    ):
        if site not in source(method):
            raise ValueError("unexpected x86 operation: " + site)
    if packed:
        chain = source("hash::impl::chain_ends")
        if not all(site in chain for site in ("address.set_position((first + lane) as u32, 0)",
                   "for (input, node) in inputs.iter_mut().zip(&nodes)",
                   "input[PREFIX_BYTES - 1] = step; input[PREFIX_BYTES..].copy_from_slice(node.as_slice())")):
            raise ValueError("packed chain order changed")
    if os.getenv("LEAN_COVERAGE_AUDIT"):
        for path, (_, _, *projection) in paths.items():
            if projection:
                receipts[path]["binding"] = binding(path, source(path), projection[0])
    plan = (int(width), packed, reverse, compare == "Ne", "--features" in variant["command"]
            and "asm-keccak" in variant["command"])
    return plan, receipts


def selection(name, plan):
    data = ", ".join(str(x).lower() for x in plan)
    return f"""module
public import X86Lanes
@[expose] public section
namespace V160.X86.Selected

def plan : Plan := ⟨{data}⟩

theorem configuration : plan.valid ∧ plan.width = {4 if name.startswith('avx2') else 2} ∧
    plan.asm = {str(name.endswith('-asm')).lower()} := by
  unfold Plan.valid
  decide

end V160.X86.Selected
""".encode()


def configurations(variants):
    names = [v["variant"] for v in variants]
    if sorted(names) != sorted(X86):
        raise ValueError("incomplete x86 matrix")
    for variant in variants:
        scalar.translation.check_configuration(variant, v160=True)


def unchanged(binding, fresh):
    if binding != fresh:
        raise ValueError("stale x86 translation")


def reject(check, message):
    try:
        check()
    except ValueError as error:
        if str(error) == message:
            return
        raise
    raise RuntimeError("control accepted: " + message)


def compile_proof(folder, name, data, env, *, failure=()):
    if re.search(rb"\b(?:sorry|admit|axiom|native_decide|implemented_by|ofReduceBool|skipKernelTC)\b", data):
        raise ValueError("proof escape in " + name)
    (folder / (name + ".lean")).write_bytes(data)
    return scalar.check(folder, name, env, reject=failure)


def read_scalar(path):
    evidence = json.loads(path.read_bytes())
    parents = json.loads((path.parent / "X86Search.json").read_bytes())
    if (evidence["pins"] != json.loads((HERE / "upstream.json").read_bytes()) or
            evidence["driver_sha256"] != sha(Path(scalar.__file__).read_bytes()) or
            parents["scalar_evidence"] != sha(path.read_bytes()) or
            parents["checker"] != sha(Path(search.__file__).read_bytes()) or
            parents["modules"]["V160/X86Search"] != sha((HERE / "X86Search.lean").read_bytes()) or
            "scalar" not in evidence["backends"]):
        raise ValueError("stale scalar or search evidence")
    return evidence


def scalar_identity(parent, translation, charon, aeneas):
    """Bind fresh extractions to the exact tools and input of the proved scalar run."""
    report = scalar.translation.load_translation(translation, v160_scalar=True)
    if (sha((translation / "report.json").read_bytes()) != parent["translation_report_sha256"]
            or report["results"][0]["generated_sha256"] != parent["backends"]["scalar"]["bodies"]
            or report["sources"] != parent["pins"]["rust"]["sources"]
            or report["translator_sha256"] != sha(Path(scalar.translation.__file__).read_bytes())
            or report["aeneas_binary"]["sha256"] != sha(aeneas.read_bytes())):
        raise ValueError("different scalar translation or translator")
    manifest = json.loads((scalar.translation.ROOT / report["extraction_run"] / "manifest.json").read_bytes())
    identity = scalar.translation.extraction.identity(charon)
    if any(manifest.get(key) != value for key, value in identity.items()):
        raise ValueError("different scalar revision, sources or extraction tools")
    return identity


def run_profiles(root, check, validate):
    """Keep profile failures independent. Shared inputs and the final gate are mandatory."""
    failures, variants, bindings = [], [], set()
    for name in X86:
        folder = root / name
        folder.mkdir()
        start = time.monotonic()
        try:
            variant, claims = check(name, folder)
            variants.append(variant)
            bindings.update(claims)
        except Exception:
            failures.append(name)
            error = traceback.format_exc()
            (folder / "failure.log").write_text(error, encoding="utf-8")
            print(name, error, file=sys.stderr, flush=True)
        result = {"variant": name, "passed": name not in failures, "seconds": time.monotonic() - start}
        (folder / "result.json").write_text(json.dumps(result) + "\n", encoding="utf-8")
        if not result["passed"]:
            validate()
    if failures:
        raise RuntimeError("failed x86 profiles: " + ", ".join(failures))
    validate()
    configurations(variants)
    reject(lambda: configurations(variants[:-1]), "incomplete x86 matrix")
    record_bindings("V160", bindings)


def main(path, matrix=None, *, translation=None, target_dir=None):
    parent = read_scalar(path)
    artifacts = {}
    if matrix:
        full = scalar.translation.load_extraction(matrix)
        if full["sources"] != parent["pins"]["rust"]["sources"]:
            raise ValueError("different scalar and x86 source inputs")
        variants = {v["variant"]: v for v in full["variants"] if v["variant"] != "scalar"}
        configurations(list(variants.values()))
    else:
        charon = Path(shutil.which("charon")).resolve(strict=True)
        aeneas = Path(shutil.which("aeneas")).resolve(strict=True)
        identity = scalar_identity(parent, translation, charon, aeneas)

    def validate():
        if (read_scalar(path) != parent or
                (matrix and scalar.translation.load_extraction(matrix) != full) or
                (not matrix and scalar_identity(parent, translation, charon, aeneas) != identity) or
                any(sha(file.read_bytes()) != digest for file, digest in artifacts.items())):
            raise ValueError("source or proof input changed during check")

    root = FORMAL / ".cache/x86-runs" / str(time.time_ns())
    root.mkdir(parents=True)
    env = os.environ | {"LEAN_PATH": os.pathsep.join([str(root), str(path.parent), os.environ["LEAN_PATH"]])}
    modules = {name: (HERE / (name + ".lean")).read_bytes()
               for name in ("X86Lanes", "X86Paths", "X86Source", "X86SourceAudit")}
    for name in ("X86Lanes", "X86Paths"):
        compile_proof(root, name, modules[name], env)

    def check(name, folder):
        if matrix:
            extraction, manifest, variant = matrix, full, variants[name]
        else:
            extraction, manifest = scalar.translation.extraction.extract(
                charon, [name], v160=True, target_dir=target_dir)
            variant, = manifest["variants"]
            if variant["variant"] != name or any(manifest.get(k) != v for k, v in identity.items()):
                raise ValueError("different x86 profile or extraction identity")
            scalar.translation.check_configuration(variant, v160=True)
        source = extraction / name / "lean_sphincs.llbc"
        data = source.read_bytes()
        metadata = extraction / "manifest.json"
        manifest_data = metadata.read_bytes()
        if sha(data) != variant["sha256"] or json.loads(manifest_data) != manifest:
            raise ValueError("stale extraction: " + name)
        artifacts[source] = variant["sha256"]
        artifacts[metadata] = sha(manifest_data)
        llbc = json.loads(data)["translated"]
        plan, receipts = lower(llbc, variant)
        binding = selection(name, plan)
        local = env | {"LEAN_PATH": str(folder) + os.pathsep + env["LEAN_PATH"]}
        compile_proof(folder, "X86Selection", binding, local)
        compile_proof(folder, "X86Source", modules["X86Source"], local)
        log = compile_proof(folder, "X86SourceAudit", modules["X86SourceAudit"], local)
        if "audited x86 source" not in log:
            raise RuntimeError("missing x86 audit: " + name)

        # Exercise the generated schedule, independently of the source pins.
        group = next(f for f in llbc["fun_decls"] if f and name_of(f).endswith("::wots::recover_group"))
        meta = group["item_meta"]
        original = meta["source_text"]
        meta["source_text"] = original.replace("next[lane]", "next[0]")
        reject(lambda: lower(llbc, variant), "unexpected x86 operation: nodes[chains[lane]] = next[lane]")
        meta["source_text"] = original
        bad = selection(name, (*plan[:2], True, *plan[3:]))
        reject(lambda: unchanged(bad, binding), "stale x86 translation")
        compile_proof(folder, "Reversed", bad, local, failure=("is false",))
        unchanged((folder / "X86Selection.lean").read_bytes(), selection(name, lower(llbc, variant)[0]))
        evidence = {
            "scope": "specialized Charon control-flow and lane projection against checked scalar contracts",
            "whole_crate_aeneas": False,
            "assumptions": ["LLBC lowering and scalar primitive correspondence",
                            "value copies, array, iterator and reader semantics",
                            "lane-wise Keccak on the selected SIMD target",
                            "Alloy assembly implements Keccak" if plan[4] else "Alloy implements Keccak"],
            "source": variant, "source_snapshot": manifest["sources"],
            "manifest": artifacts[metadata],
            "scalar": sha(path.read_bytes()), "search": sha((path.parent / "X86Search.json").read_bytes()),
            "checker": sha(Path(__file__).read_bytes()), "translation": sha(binding),
            "lean": parent["lean"], "bodies": receipts,
            "proofs": {k: sha(v) for k, v in modules.items()}, "audit": log.strip(),
            "rejected": ["missing configuration", "stale binding", "wrong result lane", "reversed lanes"],
        }
        (folder / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
        print(name, log.strip(), flush=True)
        return variant, {row["binding"] for row in receipts.values() if "binding" in row}

    run_profiles(root, check, validate)
    print(root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("matrix", nargs="?", type=Path, help="existing standalone five-profile extraction")
    inputs.add_argument("--translation-run", type=Path, help="reuse the verified scalar translation")
    parser.add_argument("--target-dir", type=Path)
    args = parser.parse_args()
    main(args.evidence.resolve(strict=True), args.matrix, translation=args.translation_run,
         target_dir=args.target_dir)
