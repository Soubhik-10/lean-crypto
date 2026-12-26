module
public import Dsa.SlhWrapper

@[expose] public section
namespace Dsa.Native.Slh.Verify
open LeanCrypto Wire Engine

variable {p : SlhParams}

/-- At an exact multiple, chunks_exact takes every byte once. -/
private theorem rows (xs : Bytes) (w k : Nat) (pos : 0 < w) (len : xs.length = k * w) :
    (chunks xs w).length = k ∧ (∀ row ∈ chunks xs w, row.length = w) ∧
    (chunks xs w).flatten = xs := by
  have count : ∀ (ys : Bytes) j, ys.length = j * w →
      (ys.length + w - 1) / w = j := by
    intro ys j h
    rw [h, Nat.mul_comm, show w*j + w - 1 = w*j + (w-1) by omega,
      Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  induction k generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    simp [chunks, this, Nat.div_eq_of_lt (show w-1 < w by omega)]
  | succ k ih =>
    rw [Nat.succ_mul] at len
    have rest : (xs.drop w).length = k * w := by simp [len]
    have step : chunks xs w = xs.take w :: chunks (xs.drop w) w := by
      rw [chunks, chunks, count xs (k+1) (by rw [Nat.succ_mul, len]), count _ _ rest,
        List.range_succ_eq_map]
      simp [List.map_map, Function.comp_def, List.drop_drop, Nat.mul_succ, Nat.add_comm]
    obtain ⟨a,b,c⟩ := ih _ rest
    rw [step]
    simp [a, c, show w ≤ xs.length by omega]
    exact b

private theorem decode (xs : Bytes) (n k : Nat) (pos : 0 < n) (len : xs.length = k*n) :
    (read n xs).length = k ∧ nodes (read n xs) = xs := by
  obtain ⟨a,b,c⟩ := rows xs n k pos len
  refine ⟨by simp [Wire.read, a], ?_⟩
  unfold Wire.read nodes
  rw [List.map_map, ← c] -- use the original fields in the decoder
  rw [chunks_flatten _ _ pos b]
  congr 1
  exact (List.map_congr_left (g := id) fun z hz => by
    simp [parse, b z hz]).trans (List.map_id _)

def readTree (n : Nat) (row : Bytes) : ForsPart n :=
  ((parse n (row.take n)).getD (Vector.replicate n 0), read n (row.drop n))

def readLayer (n : Nat) (row : Bytes) : XmssPart n :=
  let (sig,auth) := RustSlhApi.layerSplit n row
  (read n sig, read n auth)

def parts (p : SlhParams) (rest : Bytes) :=
  ((chunks (rest.take (forsBytes p)) (forsStride p)).map (readTree p.n),
   (chunks (rest.drop (forsBytes p)) (xmssStride p)).map (readLayer p.n))

/-- The Rust splits precede node decoding. No default field is observed,
    even for arbitrary bytes imported as a correctly sized signature. -/
theorem consume (v : Supported p) (sig : Field (RustSlh.signatureLen p)) :
    let r := sig.toList.take p.n
    let rest := sig.toList.drop p.n
    let (fs,xs) := parts p rest
    r.length = p.n ∧ fs.length = p.forsTrees ∧ xs.length = p.layers ∧
    (∀ a ∈ fs, a.2.length = p.forsHeight) ∧
    (∀ a ∈ xs, a.1.length = 2*p.n+3 ∧ a.2.length = p.xmssHeight) ∧
    payload fs xs = rest ∧ parts p rest = split p rest := by
  let rest := sig.toList.drop p.n
  obtain ⟨r,fl,xl,_⟩ := Wire.consume p sig
  have pos := v.positive
  have fp : 0 < forsStride p := Nat.mul_pos (by omega) pos
  have xp : 0 < xmssStride p := Nat.add_pos_left (Nat.mul_pos (by omega) pos) _
  obtain ⟨fk,fw,ff⟩ := rows _ _ _ fp fl
  obtain ⟨xd,xw,xf⟩ := rows _ _ _ xp xl
  have forest : ∀ row ∈ chunks (rest.take (forsBytes p)) (forsStride p),
      (readTree p.n row).2.length = p.forsHeight ∧ writeFors (readTree p.n row) = row := by
    intro row hr
    have len := fw row hr
    rw [forsStride, Nat.add_mul, Nat.one_mul] at len
    have first : (row.take p.n).length = p.n := by simp [len]
    obtain ⟨a,b⟩ := decode (row.drop p.n) _ p.forsHeight pos (by simp [len])
    unfold nodes at b
    exact ⟨a, by simp [writeFors, nodes, readTree, parse, first, b]⟩
  have layers : ∀ row ∈ chunks (rest.drop (forsBytes p)) (xmssStride p),
      ((readLayer p.n row).1.length = 2*p.n+3 ∧ (readLayer p.n row).2.length = p.xmssHeight) ∧
      writeXmss (readLayer p.n row) = row := by
    intro row hr
    have len := xw row hr
    rw [xmssStride] at len
    obtain ⟨a,b⟩ := decode (row.take ((2*p.n+3)*p.n)) _ (2*p.n+3) pos (by simp [len])
    obtain ⟨c,d⟩ := decode (row.drop ((2*p.n+3)*p.n)) _ p.xmssHeight pos (by simp [len])
    have app (x y : Path p.n) : nodes (x ++ y) = nodes x ++ nodes y := by simp [nodes]
    exact ⟨⟨a,c⟩, by simp only [writeXmss, readLayer, RustSlhApi.layerSplit, app,b,d,List.take_append_drop]⟩
  let fs := (parts p rest).1
  let xs := (parts p rest).2
  have f : fs.length = p.forsTrees := (List.length_map ..).trans fk
  have x : xs.length = p.layers := (List.length_map ..).trans xd
  have a : ∀ y ∈ fs, y.2.length = p.forsHeight := by
    intro y hy
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hy
    exact (forest row hr).1
  have b : ∀ y ∈ xs, y.1.length = 2*p.n+3 ∧ y.2.length = p.xmssHeight := by
    intro y hy
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hy
    exact (layers row hr).1
  have reencode : payload fs xs = rest := by
    simp only [payload, fs, xs, parts, List.map_map, Function.comp_def]
    rw [List.map_congr_left (g := id) (fun row hr => (forest row hr).2),
        List.map_congr_left (g := id) (fun row hr => (layers row hr).2),
        List.map_id, List.map_id, ff, xf, List.take_append_drop]
  refine ⟨r,f,x,a,b,reencode,?_⟩
  have exactParts := (packet p pos (Vector.replicate p.n 0) fs xs f x a b).2
  rw [reencode] at exactParts
  exact exactParts.symm

/-- The scalar loop shifts its local index after choosing each pair.
    The batched path projects to the same level and global FORS index. -/
theorem climb_eq {α : Type} (parent : Nat → Nat → α × α → α)
    (target : Nat) (node : α) (path : List α) :
    RustSlhApi.climb parent 0 target node path = Merkle.climb Prod.mk parent node target path := by
  have loop (level : Nat) (value : α) (siblings : List α) :
      RustSlhApi.climb parent level (target / 2^level) value siblings =
        (siblings.zipIdx level).foldlM (m := Id) (fun v (sibling,z) =>
          parent (z+1) (target / 2^(z+1))
            (if target / 2^z % 2 = 0 then (v,sibling) else (sibling,v))) value := by
    induction siblings generalizing level value with
    | nil => rfl
    | cons sibling rest ih =>
      have index : (target / 2^level) >>> 1 = target / 2^(level+1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add]
      rw [RustSlhApi.climb, index, Nat.and_one_is_mod, ih]
      rfl
  unfold Merkle.climb
  simpa only [Nat.pow_zero, Nat.div_one] using loop 0 node path

/-- A streaming SHAKE call receives its updates in order. A projected
    one- or two-child invocation receives a public seed and a full address.
    The latter covers both scalar calls and individual SIMD lanes. -/
structure Hashes (p : SlhParams) where
  stream : List Bytes → (n : Nat) → Field n
  tweak : Bytes → Address → Bytes → Field p.n

structure HashContract (h : Hashes p) (shake : Shake) : Prop where
  stream : ∀ pieces n, h.stream pieces n = shake pieces.flatten n
  tweak : ∀ seed addr data, h.tweak seed addr data = shake (seed ++ addr.bytes ++ data) p.n

variable (v : Supported p) (h : Hashes p) (shake : Shake) (ok : HashContract h shake)
  (bits : Nat) (wide : 32 ≤ bits)
include ok

def paths (h : Hashes p) (bits : Nat) (r pk msg ctx : Bytes) : Indices :=
  let digest := h.stream [r, pk, [0,ctx.length.toUInt8], ctx, msg] p.digestBytes
  let (md, tree, leaf) := RustSlhApi.fields p digest.toList
  ⟨(List.range p.forsTrees).map (forsIndex md p.forsHeight), index tree p.treeBits,
    index leaf p.xmssHeight % 2^bits⟩

include v wide in
theorem paths_eq (r pk msg ctx : Bytes) :
    paths h bits r pk msg ctx = indices shake p r pk (frame ctx msg) := by
  have bound := v.bounds.2.2.2.1
  have cast (leaf : Bytes) : index leaf p.xmssHeight % 2^bits = index leaf p.xmssHeight := by
    rw [index_low_bits _ _ (by omega)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [paths, ok.stream, indices, frame, cast]

/-- Each WOTS chain starts at its public digit. Splitting the steps at
    any intermediate lane flush preserves the addressed sequence. -/
def walk (h : Hashes p) (seed : Bytes) (layer tree leaf chain first stop : Nat) (x : Field p.n) :=
  (List.range' first (stop-first)).foldl (fun value j =>
    h.tweak seed (address layer tree RustSlhApi.wotsHash leaf chain j) value.toList) x

theorem walk_eq (seed : Bytes) (layer tree leaf chain d mid : Nat) (x : Field p.n)
    (lo : d ≤ mid) (hi : mid ≤ 15) :
    walk h seed layer tree leaf chain mid 15 (walk h seed layer tree leaf chain d mid x) =
    (wots shake p.n [] seed layer tree leaf).walk chain d 15 x := by
  rw [walk, walk, ← List.foldl_append,
      show List.range' mid (15-mid) = List.range' (d + (mid-d)) (15-mid) by rw [Nat.add_sub_of_le lo],
      List.range'_append_1, show mid-d + (15-mid) = 15-d by omega]
  simp only [ok.tweak]
  rfl

def recover (h : Hashes p) (seed : Bytes) (layer tree leaf : Nat)
    (msg : Field p.n) (sig : Path p.n) :=
  let ends := List.zipWith (fun x digit =>
    walk h seed layer tree leaf digit.2 digit.1 15 x) sig (digits msg.toList).zipIdx
  h.stream [seed, (address layer tree RustSlhApi.wotsPk leaf 0 0).bytes, nodes ends] p.n

theorem recover_eq (seed : Bytes) (layer tree leaf : Nat) (msg : Field p.n) (sig : Path p.n) :
    recover h seed layer tree leaf msg sig =
      (wots shake p.n [] seed layer tree leaf).recover msg.toList sig := by
  unfold recover Wots.recover
  rw [List.zipWith_comm]
  simp only [ok.stream, List.flatten_cons, List.flatten_nil, List.append_nil,
    ← List.append_assoc, walk, ok.tweak]
  rfl

def forestRoot (h : Hashes p) (seed : Bytes) (ix : Indices) (fs : List (ForsPart p.n)) :=
  let tree := address 0 ix.tree RustSlhApi.forsTree ix.leaf
  let roots := List.zipWith (fun i part =>
    let leaf := h.tweak seed (tree 0 i) part.1.toList
    RustSlhApi.climb (fun level j pair =>
      h.tweak seed (tree level j) (pair.1.toList ++ pair.2.toList)) 0 i leaf part.2) ix.targets fs
  h.stream [seed, (address 0 ix.tree RustSlhApi.forsRoots ix.leaf 0 0).bytes, nodes roots] p.n

theorem forest_eq (seed : Bytes) (ix : Indices) (fs : List (ForsPart p.n)) :
    forestRoot h seed ix fs =
      (forest shake p.n [] seed ix.tree ix.leaf).verify ix.targets fs := by
  simp only [forestRoot, Fors.verify, forest, node, ok.stream, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, climb_eq, ok.tweak]

def layers (h : Hashes p) (bits : Nat) (seed : Bytes) :
    Nat → Nat → Nat → Field p.n → List (XmssPart p.n) → Field p.n
  | _, _, _, node, [] => node
  | layer, tree, target, node, part :: rest =>
    let leaf := recover h seed layer tree target node part.1
    let parent := fun height i (lr : Field p.n × Field p.n) =>
      h.tweak seed (address layer tree RustSlhApi.tree 0 height i) (lr.1.toList ++ lr.2.toList)
    let root := RustSlhApi.climb parent 0 target leaf part.2
    let (next, key) := RustSlhApi.ascend bits p.xmssHeight tree
    layers h bits seed (layer+1) next key root rest

include wide in
theorem layers_eq (seed : Bytes) (layer tree target : Nat)
    (node : Field p.n) (xs : List (XmssPart p.n)) :
    layers h bits seed layer tree target node xs =
      (hypertree shake v [] seed).verify layer tree target node xs := by
  have fits : p.xmssHeight ≤ bits := Nat.le_trans v.bounds.2.2.2.1 (by omega)
  induction xs generalizing layer tree target node with
  | nil => rfl
  | cons part rest ih =>
    rw [layers, Hypertree.verify]
    simp only [RustSlhApi.ascend, ascend_leaf _ _ _ fits, Nat.shiftRight_eq_div_pow,
      recover_eq h shake ok, climb_eq, ok.tweak, ih]
    rfl

/-- Run the guarded verifier on the original slices, with no key or
    signature witness. Both imported key fields feed H_msg. Only the
    first field seeds the addressed hashes. -/
def verify (h : Hashes p) (bits : Nat) (pk msg ctx sig : Bytes) : Bool :=
  if RustSlhApi.verifierGuard p pk ctx sig then
    let seed := pk.take p.n
    let ix := paths h bits (sig.take p.n) pk msg ctx
    let (fs,xs) := parts p (sig.drop p.n)
    let root := layers h bits seed 0 ix.tree ix.leaf (forestRoot h seed ix fs) xs
    RustSlhApi.compareRoot root pk
  else false

omit ok in
theorem guards (p : SlhParams) (pk ctx sig : Bytes) :
    RustSlhApi.verifierGuard p pk ctx sig = true ↔
      ctx.length ≤ 255 ∧ pk.length = 2*p.n ∧ sig.length = RustSlh.signatureLen p := by
  simp [RustSlhApi.verifierGuard, and_assoc]

omit ok in
theorem rejected (pk msg ctx sig : Bytes)
    (bad : 255 < ctx.length ∨ pk.length ≠ 2*p.n ∨
      sig.length < RustSlh.signatureLen p ∨ RustSlh.signatureLen p < sig.length) :
    verify h bits pk msg ctx sig = false := by
  rw [verify, ite_eq_right (by rw [guards]; omega)]

omit ok in
theorem boundary (p : SlhParams) (pk sig : Bytes) (key : pk.length = 2*p.n)
    (size : sig.length = RustSlh.signatureLen p) (ctx : Bytes) (len : ctx.length = 255) :
    RustSlhApi.verifierGuard p pk ctx sig = true ∧
    ∀ b, RustSlhApi.verifierGuard p pk (b :: ctx) sig = false := by
  simp [← Bool.not_eq_true, guards, key, size, len]

omit ok in
include v in
/-- Neither zip discards nodes. Every message processed by wots_recover
    at a layer is an n-byte hash, including the root of the FORS forest. -/
theorem zip_sizes (pk msg ctx : Bytes) (sig : Field (RustSlh.signatureLen p)) :
    let ix := paths h bits (sig.toList.take p.n) pk msg ctx
    let (fs,xs) := parts p (sig.toList.drop p.n)
    ix.targets.length = fs.length ∧
      ∀ part ∈ xs, ∀ m : Field p.n, (digits m.toList).length = part.1.length := by
  obtain ⟨_,k,_,_,shape,_⟩ := consume v sig
  refine ⟨by simp [paths, k], ?_⟩
  intro part mem m
  have d := (digits_spec m.toList (by rw [m.length_toList]; exact v.small)).1
  rw [d, m.length_toList, (shape _ mem).1]

include wide in
theorem verdict_eq (key : Dsa.Slh.Public p.n) (msg ctx : Bytes) (short : ctx.length ≤ 255)
    (sig : Field (RustSlh.signatureLen p)) :
    verify h bits key.toList msg ctx sig.toList =
      verdict shake v key.toList (frame ctx msg) sig := by
  rw [verify, ite_eq_left ((guards _ _ _ _).mpr ⟨short,key.length_toList,sig.length_toList⟩)]
  have same := (consume v sig).2.2.2.2.2.2
  simp only [paths_eq v h shake ok bits wide, same, layers_eq v h shake ok bits wide,
    forest_eq h shake ok]
  rfl

include wide in
theorem imported (key : Dsa.Slh.Public p.n) (msg ctx sig : Bytes) :
    verify h bits key.toList msg ctx sig = Dsa.Slh.verifyWithContext (engine shake v) key msg ctx sig := by
  by_cases short : ctx.length < 256
  · by_cases size : sig.length = RustSlh.signatureLen p
    · let field : Field (RustSlh.signatureLen p) := ⟨sig.toArray, by simp [size]⟩
      have equal : field.toList = sig := by simp [field]
      rw [← equal, verdict_eq v h shake ok bits wide _ _ _ (by omega)]
      exact (Dsa.Slh.verify_encoded (engine shake v) key msg ctx short field).symm
    · rw [rejected h bits _ _ _ _ (by omega), Dsa.Slh.wrong_length _ _ _ _ _ size]
  · rw [rejected h bits _ _ _ _ (by omega)]
    simp [Dsa.Slh.verifyWithContext, short]

/-- A raw key succeeds exactly when it imports and its public verification
    predicate holds. No secret or signature generation premise occurs here. -/
def Source (p : SlhParams) : Prop :=
  ∃ v : Supported p, ∀ (h : Hashes p) (shake : Shake), HashContract h shake →
    ∀ (bits : Nat), 32 ≤ bits → ∀ pk msg ctx sig,
      verify h bits pk msg ctx sig = true ↔ ∃ key : Dsa.Slh.Public p.n,
        RustSlhApi.importBytes (2*p.n) pk = .ok key ∧
        Dsa.Slh.verifyWithContext (engine shake v) key msg ctx sig = true

omit ok in
theorem source (v : Supported p) : Source p := by
  refine ⟨v, ?_⟩
  intro h shake ok bits wide pk msg ctx sig
  have imp (key : Dsa.Slh.Public p.n) :
      RustSlhApi.importBytes (2*p.n) pk = .ok key ↔ pk = key.toList :=
    Dsa.Slh.try_from_bytes () pk key
  constructor
  · intro accepted
    have size : pk.length = 2*p.n := by
      apply Decidable.byContradiction
      intro bad
      rw [rejected h bits _ _ _ _ (.inr (.inl bad))] at accepted
      contradiction
    let key : Dsa.Slh.Public p.n := ⟨pk.toArray, by simp [size]⟩
    have equal : pk = key.toList := by simp [key]
    refine ⟨key, (imp _).mpr equal, ?_⟩
    rw [← imported v h shake ok bits wide, ← equal, accepted]
  · rintro ⟨key,parsed,accepted⟩
    rw [(imp key).mp parsed, imported v h shake ok bits wide]
    exact accepted

end Dsa.Native.Slh.Verify
