module
public import Dsa.Native.SlhEffects
public import Dsa.Native.SlhVerify

@[expose] public section
namespace Dsa.Native.Slh.Construction
open LeanCrypto Wire Engine

variable {n : Nat}

/-- tree.rs allocates fifteen stack slots. The path is a separate mutable
    byte slice, empty when the caller only needs the root. -/
structure Buffer (n : Nat) where
  stack : Fin 15 → Field n
  auth : Bytes

def encode (height : Nat) (keep : Bool) (s : Tree.State (Field n)) : Buffer n :=
  ⟨fun i => s.stack i.val, if keep then nodes ((List.range height).map s.auth) else []⟩

def copy (buf : Bytes) (level : Nat) (node : Field n) :=
  buf.take (level*n) ++ node.toList ++ buf.drop (level*n+n)

theorem write_slot (path : Nat → Field n) (height level : Nat) (lt : level < height)
    (node : Field n) :
    let buf := nodes ((List.range height).map path)
    level*n+n ≤ buf.length ∧ copy buf level node =
      nodes ((List.range height).map fun j => if j = level then node else path j) := by
  have split : List.range height = List.range level ++ [level] ++
      List.range' (level+1) (height-(level+1)) := by
    rw [← List.range_succ]
    simpa [List.range_eq_range',Nat.add_sub_of_le lt] using
      (@List.range'_append_1 0 (level+1) (height-(level+1))).symm
  have pre : (List.range level).map (fun j => if j = level then node else path j) =
      (List.range level).map path :=
    List.map_congr_left fun j h => ite_eq_right (Nat.ne_of_lt (List.mem_range.mp h))
  have post : (List.range' (level+1) (height-(level+1))).map
      (fun j => if j = level then node else path j) =
      (List.range' (level+1) (height-(level+1))).map path := by
    apply List.map_congr_left
    intro j hj
    have := (List.mem_range'_1.mp hj).1
    exact ite_eq_right (by omega)
  dsimp only
  constructor
  · rw [nodes_length,List.length_map,List.length_range,← Nat.succ_mul]
    exact Nat.mul_le_mul_right n lt
  · have pref : (nodes ((List.range level).map path)).length = level*n := by
      simp [nodes_length]
    have pair : (nodes ((List.range level).map path) ++ (path level).toList).length =
        level*n+n := by rw [List.length_append, pref, Vector.length_toList]
    have join (a b : Path n) : nodes (a ++ b) = nodes a ++ nodes b := by simp [nodes]
    simp only [split,List.map_append,pre,post,List.map_cons,List.map_nil,ite_true,join,
      show ∀ x : Field n, nodes [x] = x.toList by simp [nodes], copy]
    rw [List.drop_left' pair, List.append_assoc, List.append_assoc, List.take_left' pref,List.append_assoc]

variable (parent : Nat → Nat → Field n × Field n → Field n)
  (target : Nat)

def store (buf : Buffer n) (level : Nat) (v : Field n) : Buffer n :=
  {buf with stack := fun j => if j.val = level then v else buf.stack j}

def record (buf : Buffer n) (level index : Nat) (left right : Field n) : Buffer n :=
  if buf.auth ≠ [] ∧ index = target >>> (level+1) then
    let sibling := if (target >>> level) &&& 1 = 0 then right else left
    {buf with auth := copy buf.auth level sibling}
  else buf

def push : Nat → Nat → Nat → Field n → Buffer n → Buffer n
  | 0, level, _, v, s => store s level v
  | fuel+1, level, i, v, s =>
    if i &&& 1 = 1 then
      let left := s.stack (Fin.ofNat 15 level)
      let idx := i >>> 1
      push fuel (level+1) idx (parent (level+1) idx (left, v))
        (record target s level idx left v)
    else store s level v

theorem record_eq (pos : 0 < n) (keep : Bool) (height level index : Nat)
    (lt : level < height) (s : Tree.State (Field n)) (left right : Field n) :
    record target (encode height keep s) level index left right =
      encode height keep (Tree.record target keep s level index left right) := by
  have nonempty : nodes ((List.range height).map s.auth) ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    simp only [nodes_length,List.length_map,List.length_range,List.length_nil] at len
    exact (Nat.ne_of_gt (Nat.mul_pos (by omega) pos)) len
  cases keep
  · simp [record,encode,Tree.record]
  · by_cases hit : index = target / 2^(level+1)
    · simp [record,encode,Tree.record,nonempty,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod,
        hit,(write_slot s.auth height level lt _).2]
    · simp [record,encode,Tree.record,Nat.shiftRight_eq_div_pow,hit]

/-- Invariant at each iteration of the inner loop. 'fuel' is the remaining
    height so even the last stack store uses a valid slot. -/
theorem push_eq (pos : 0 < n) (keep : Bool) (height : Nat) (cap : height ≤ 14)
    (fuel level i : Nat) (sum : level + fuel = height)
    (v : Field n) (s : Tree.State (Field n)) :
    level < 15 ∧ push parent target fuel level i v (encode height keep s) =
      encode height keep (Tree.push parent target keep fuel level i v s) := by
  refine ⟨by omega,?_⟩
  induction fuel generalizing level i s v with
  | zero => rfl
  | succ fuel ih =>
    rw [push,Tree.push,Nat.and_one_is_mod]
    split
    · have left : (encode height keep s).stack (Fin.ofNat 15 level) = s.stack level := by
        change s.stack (level%15) = _
        rw [Nat.mod_eq_of_lt (by omega)]
      simp only [left, Nat.shiftRight_eq_div_pow,Nat.pow_one, record_eq target pos keep height
        level _ (by omega)]
      exact ih _ _ (by omega) _ _
    · rfl

def indicesOf (height target : Nat) :=
  List.range' ((target >>> height) <<< height) (2^height)

theorem indices_eq (height : Nat) :
    indicesOf height target = List.range' ((target / 2^height) * 2^height) (2^height) := by
  simp only [indicesOf,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]

/-- The callback writes the selected value only at the target. -/
def selected {α : Type} (height : Nat) (value : Nat → α) : Option α :=
  (indicesOf height target).foldl (fun old i => if i = target then some (value i) else old) none

theorem capture {α : Type} (value : Nat → α) (xs : List Nat) (old : Option α) :
    xs.foldl (fun old i => if i = target then some (value i) else old) old =
    if target ∈ xs then some (value target) else old := by
  induction xs generalizing old with
  | nil => simp
  | cons j js ih =>
    by_cases eq : j = target
    · simp [eq,ih]
    · simp [eq,Ne.symm eq,ih]

theorem selected_eq {α : Type} (height : Nat) (value : Nat → α) :
    selected target height value = some (value target) := by
  rw [selected, indices_eq, capture, ite_eq_left (Tree.visits_target target height).1]

def build (leaf : Nat → Field n) (keep : Bool) (height : Nat) (s : Tree.State (Field n)) :=
  (indicesOf height target).foldl
    (fun buf i => push parent target height 0 i (leaf i) buf) (encode height keep s)

theorem build_by (source leaf : Nat → Field n) (keep : Bool) (height : Nat)
    (pos : 0 < n) (cap : height ≤ 14) (s : Tree.State (Field n))
    (agree : ∀ i ∈ indicesOf height target, source i = leaf i) :
    build parent target source keep height s =
      encode height keep (Tree.sweep leaf parent target keep height height (target / 2^height) s) := by
  rw [build,indices_eq,Tree.sweep]
  rw [indices_eq] at agree
  generalize List.range' _ _ = xs at *
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldl_cons,List.foldl_cons,agree i (by simp),(push_eq parent target pos keep height cap
      height 0 i (by omega) _ s).2,ih _ (fun j h => agree j (by simp [h]))]

def rootAt (buf : Buffer n) (height : Nat) := buf.stack (Fin.ofNat 15 height)

theorem root_eq (height : Nat) (cap : height ≤ 14) (keep : Bool) (s : Tree.State (Field n)) :
    rootAt (encode height keep s) height = s.stack height := by
  change s.stack (height%15) = _
  rw [Nat.mod_eq_of_lt (by omega)]

/-- Only the per-leaf operations are supplied by the scalar or SIMD
    implementation. The traversal, addresses and all copies are explicit. -/
structure Ops (n : Nat) where
  wotsLeaf : Wots (Field n) → Field n
  wotsSig : Wots (Field n) → Field n → Path n
  group : Fors (Field n) → Nat → Nat → Nat → Path n × Option (Field n)
  width : Nat

structure Ordered (ops : Ops n) : Prop where
  width : 0 < ops.width
  leaf : ∀ w, ops.wotsLeaf w = w.leaf n
  sig : ∀ w msg, ops.wotsSig w msg = w.sign msg.toList
  group : ∀ f first count goal, ops.group f first count goal =
    ((List.range' first count).map (fun j => f.hash j (f.secret j)),
      if first ≤ goal ∧ goal < first+count then some (f.secret goal) else none)

variable {p : SlhParams} (v : Supported p) (shake : Shake) (ops : Ops p.n) (ok : Ordered ops)
open Dsa.Slh

def publicRoot (seed pk : Bytes) :=
  let ht := hypertree shake v seed pk
  let top := p.layers - 1
  let leaf := fun i => ops.wotsLeaf (ht.wots top 0 i)
  let buf := build (ht.parent top 0) 0 leaf false p.xmssHeight ht.initial
  (rootAt buf p.xmssHeight).toList

def checked := RustSlhApi.checkedImport p.n (publicRoot v shake ops)

include ok

theorem root_dispatch (seed pk : Bytes) :
    publicRoot v shake ops seed pk =
      ((hypertree shake v seed pk).publicRoot (p.layers-1)).toList := by
  have cap := v.bounds.2.2.2.1
  simp only [publicRoot,build_by _ _ _ _ _ _ v.positive cap _ (fun _ _ => rfl),root_eq _ cap,ok.leaf]
  rfl

theorem checked_iff (raw : Bytes) (sk : Secret p.n) :
    checked v shake ops raw = some sk ↔ raw = sk.toList ∧
      (verifyingKey sk).toList.drop p.n =
        ((Effects.tree shake v sk).publicRoot (p.layers-1)).toList := by
  rw [checked,SlhWrapper.checked_import,root_dispatch v shake ops ok]
  simp only [Effects.tree,verifyingKey,Vector.toList_mk,RustSlhApi.publicKey]

theorem generated (seed prf pub : Field p.n) :
    checked v shake ops (RustSlhApi.newKey (engine shake v) seed prf pub) =
      some (new (engine shake v) seed prf pub) := by
  rw [checked_iff v shake ops ok]
  exact ⟨SlhWrapper.key_generation _ _ _ _,generated_root shake v seed prf pub⟩

omit ok in
theorem encoding (raw : Bytes) :
    (checked v shake ops raw).isSome ↔ raw.length = 4*p.n ∧
      raw.drop (3*p.n) = publicRoot v shake ops (raw.take p.n) ((raw.drop (2*p.n)).take p.n) := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨sk,h⟩
    obtain ⟨rfl,eq⟩ := (SlhWrapper.checked_import sk _ _).mp h
    simp only [RustSlhApi.publicKey,List.drop_drop,show 2*p.n + p.n = 3*p.n by omega] at eq
    exact ⟨sk.length_toList,eq⟩
  · rintro ⟨len,eq⟩
    let sk : Secret p.n := ⟨raw.toArray,by simp [len]⟩
    refine ⟨sk,(SlhWrapper.checked_import sk _ _).mpr ?_⟩
    simp only [sk,RustSlhApi.publicKey,Vector.toList_mk,List.drop_drop,
      show 2*p.n + p.n = 3*p.n by omega]
    exact ⟨trivial,eq⟩

omit ok in
theorem prf_independent (x y : Bytes) (same : x.length = y.length)
    (seed : x.take p.n = y.take p.n) (pk : x.drop (2*p.n) = y.drop (2*p.n)) :
    (checked v shake ops x).isSome ↔ (checked v shake ops y).isSome := by
  rw [encoding,encoding,show 3*p.n = 2*p.n + p.n by omega, ← List.drop_drop, ← List.drop_drop
    (l := y),same,seed,pk]

omit ok in
theorem shared_width (a : Supported RustSlh.SlhDsaShake256s)
    (b : Supported RustSlh.SlhDsaShake256f) (lanes : Ops 32) (raw : Bytes) :
    ((checked a shake lanes raw).isSome ∧ (checked b shake lanes raw).isSome) ↔
      raw.length = 128 ∧
      raw.drop 96 = publicRoot a shake lanes (raw.take 32) ((raw.drop 64).take 32) ∧
      raw.drop 96 = publicRoot b shake lanes (raw.take 32) ((raw.drop 64).take 32) := by
  refine (and_congr (encoding a shake lanes raw) (encoding b shake lanes raw)).trans ?_
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

/-- Trusted import enforces the width alone. For the same raw bytes,
    preparation additionally checks precisely the public root. -/
theorem ready (raw : Bytes) (sk : Secret p.n) (buf : Bytes)
    (size : buf.length = RustSlhApi.cacheLen p) :
    checked v shake ops raw = some sk ↔
      RustSlhApi.importBytes (4*p.n) raw = .ok sk ∧
      (Effects.prepare shake v sk buf).1.isSome := by
  rw [checked_iff v shake ops ok,Effects.cache_state]
  change _ ↔ tryFrom _ () raw = .ok sk ∧ (prepare shake v sk buf.length).isSome
  rw [try_from_bytes,prepare]
  rw [(Cache.prepared _ _).2.1]
  simp [size,Effects.tree]


/-- At offset j, the live cache starts at i-j. Its last group may be
    short. The returned leaf and the selected group output use that origin. -/
def cached (f : Fors (Field p.n)) (height target i : Nat) :=
  let start := (target / 2^height) * 2^height
  let lane := (i-start) % ops.width
  let first := i-lane
  let count := min (start+2^height-first) ops.width
  let values := ops.group f first count target
  (values.1[lane]?,values.2)

theorem cached_eq (f : Fors (Field p.n)) (height i : Nat)
    (member : i ∈ indicesOf height target) :
    (cached ops f height target i).1 = some (f.hash i (f.secret i)) ∧
      (i = target → (cached ops f height target i).2 = some (f.secret target)) := by
  let start := (target / 2^height) * 2^height
  let lane := (i-start) % ops.width
  let first := i-lane
  let count := min (start+2^height-first) ops.width
  rw [indices_eq] at member
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp member
  have lane_lt : lane < ops.width := Nat.mod_lt _ ok.width
  have lane_le : lane ≤ i-start := Nat.mod_le _ _
  have pos : first+lane = i := by unfold first; omega
  have bound : lane < count := by unfold count; unfold start at *; omega
  change (ops.group f first count target).1[lane]? = _ ∧
    (i = target → (ops.group f first count target).2 = _)
  rw [ok.group]
  constructor
  · simp [List.getElem?_range' bound,pos]
  · intro eq
    exact ite_eq_left (show first ≤ target ∧ target < first + count by omega)

def forsRow (f : Fors (Field p.n)) (s : Tree.State (Field p.n)) (i : Nat) :=
  let read := cached ops f p.forsHeight i
  let buf := build f.parent i (fun j => (read j).1.getD (s.stack 0)) true p.forsHeight s
  (((read i).2.map Vector.toList).getD [] ++ buf.auth,rootAt buf p.forsHeight)

include v in
theorem fors_eq (f : Fors (Field p.n)) (s : Tree.State (Field p.n)) (i : Nat) :
    let built := f.build s p.forsHeight i
    forsRow ops f s i = (writeFors (f.secret i,(List.range p.forsHeight).map built.auth),
      built.stack p.forsHeight) := by
  have cap := v.bounds.2.2.2.2.2.2.1
  have hit : i ∈ indicesOf p.forsHeight i := by
    rw [indices_eq]
    exact (Tree.visits_target _ _).1
  have same := (cached_eq i ops ok f p.forsHeight i hit).2 rfl
  have step (j) (mem : j ∈ indicesOf p.forsHeight i) :
      (cached ops f p.forsHeight i j).1.getD (s.stack 0) = f.hash j (f.secret j) := by
    rw [(cached_eq i ops ok f p.forsHeight j mem).1]
    rfl
  simp only [forsRow, same, build_by _ _ _ _ _ _ v.positive cap s step,root_eq _ cap]
  simp [writeFors,nodes,encode,Fors.build]

variable (ht : Hypertree (Field p.n)) (bits : Nat) (wide : 32 ≤ bits)
  (cache : Option Bytes)

def xmss (layer tree i : Nat) (msg : Field p.n) :=
  let keys := ht.wots layer tree
  let buf := build (ht.parent layer tree) i (fun j => ops.wotsLeaf (keys j))
    true ht.h ht.initial
  let sig := selected i ht.h (fun j => ops.wotsSig (keys j) msg)
  (nodes (sig.getD []) ++ buf.auth,rootAt buf ht.h)

def layers : Nat → Nat → Nat → Nat → Field p.n → List Bytes
  | 0, layer, tree, i, msg =>
    match cache with
    | none => [(xmss ops ht layer tree i msg).1]
    | some saved =>
      let sig := ops.wotsSig (ht.wots layer tree i) msg
      let auth := RustSlhApi.cachedPath (ht.initial.stack 0) ht.h (2^ht.h) i saved
      [nodes sig ++ nodes auth]
  | above+1, layer, tree, i, msg =>
    let out := xmss ops ht layer tree i msg
    let next := RustSlhApi.ascend bits ht.h tree
    out.1 :: layers above (layer+1) next.1 next.2 out.2

include v wide in
theorem layers_eq (height : ht.h = p.xmssHeight) (len : ht.n = p.n)
    (bytes : ht.bytes = Vector.toList) (above layer tree i : Nat) (msg : Field p.n) :
    layers ops ht bits cache above layer tree i msg =
      (match cache with
       | none => ht.sign (above+1) layer tree i msg
       | some saved => Cache.sign ht saved above layer tree i msg).map writeXmss := by
  have cap : ht.h ≤ 14 := height ▸ v.bounds.2.2.2.1
  have fits : ht.h ≤ bits := by omega
  have step (layer tree i : Nat) (msg : Field p.n) :
      let b := ht.build layer tree i true
      xmss ops ht layer tree i msg = (writeXmss
        ((ht.wots layer tree i).sign (ht.bytes msg),(List.range ht.h).map b.auth),b.stack ht.h) := by
    have agree (j : Nat) (_ : j ∈ indicesOf ht.h i) :
        ops.wotsLeaf (ht.wots layer tree j) = (ht.wots layer tree j).leaf ht.n := by
      rw [ok.leaf,len]
    simp only [xmss,selected_eq,ok.sig,build_by _ _ _ _ _ ht.h v.positive cap _ agree,
      root_eq _ cap,bytes]
    simp [writeXmss,nodes,encode,Hypertree.build]
  induction above generalizing layer tree i msg with
  | zero =>
    cases cache
    · simp only [layers,step,Hypertree.sign,List.map_cons,List.map_nil]
    · simp [layers,Cache.sign,ok.sig,bytes,writeXmss,nodes]
  | succ above ih =>
    rw [layers,step]
    simp only [RustSlhApi.ascend,ascend_leaf _ _ _ fits,Nat.shiftRight_eq_div_pow,ih]
    cases cache <;> rfl

variable (h : Verify.Hashes p) (hash : Verify.HashContract h shake)
  (sk : Secret p.n) (msg ctx dst : Bytes) (random : Option (Field p.n))

def sign :=
  RustSlhApi.writeInto p ctx dst fun _ =>
    let pk := (verifyingKey sk).toList
    let seed := sk.toList.take p.n
    let prf := (sk.toList.drop p.n).take p.n
    let rand := random.getD (pkSeed sk)
    let r := h.stream [prf,rand.toList,[0,ctx.length.toUInt8],ctx,msg] p.n
    let ix := Verify.paths h bits r.toList pk msg ctx
    let tree := hypertree shake v seed (pk.take p.n)
    let f := forest shake p.n seed (pk.take p.n) ix.tree ix.leaf
    let rows := ix.targets.map (forsRow ops f tree.initial)
    let root := f.finish (rows.map Prod.snd)
    (r, rows.map Prod.fst, layers ops tree bits cache (p.layers-1) 0 ix.tree ix.leaf root)

include wide hash

/-- Relate each computed row to the existing buffer contract, even if
    the destination or context has an invalid length. -/
theorem sign_eq :
    sign v shake ops bits cache h sk msg ctx dst random =
      Effects.sign shake v sk cache msg ctx dst (random.getD (pkSeed sk)) := by
  unfold sign Effects.sign
  congr 1
  funext u
  have layer (seed pk : Bytes) := layers_eq v ops ok (hypertree shake v seed pk)
    bits wide cache rfl rfl rfl
  simp [layer,Verify.paths_eq v h shake hash bits wide,hash.stream,randomizer,frame,
    fors_eq v ops ok,parts,Fors.sign,List.map_map,Function.comp_def]
  cases cache <;> rfl

def signature (v : Supported p) (shake : Shake) (sk : Secret p.n)
    (msg ctx : Bytes) (random : Option (Field p.n)) :=
  let m := frame ctx msg
  raw shake v (sk.toList.take p.n) (verifyingKey sk).toList m
    (randomizer (p := p) shake sk m (random.getD (pkSeed sk)))

theorem signed (bytes : Bytes) (imported : checked v shake ops bytes = some sk)
    (prepared : Effects.available shake v sk cache)
    (short : ctx.length ≤ 255) (size : dst.length = RustSlh.signatureLen p) :
    let sig := signature v shake sk msg ctx random
    sign v shake ops bits cache h sk msg ctx dst random = some sig.toList ∧
    Verify.verify h bits (verifyingKey sk).toList msg ctx sig.toList = true := by
  constructor
  · rw [sign_eq v shake ops ok bits wide cache h hash,Effects.sign_bytes _ _ _ _ _ _ _
      prepared _ short size]
    rfl
  · rw [Verify.verdict_eq v h shake hash bits wide _ _ _ short]
    exact consistent shake v _ _ _ _ ((checked_iff v shake ops ok bytes sk).mp imported).2

omit ok wide hash in
theorem scalar :
    Ordered (n := n) ⟨fun w => w.leaf n,fun w msg => w.sign msg.toList,
      fun f first count goal =>
        let slots := List.range' first count
        (slots.map (fun j => f.hash j (f.secret j)),
          slots.foldl (fun old i => if i = goal then some (f.secret i) else old) none),1⟩ := by
  refine ⟨Nat.zero_lt_succ _,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro f first count goal
  simp only [capture, List.mem_range'_1]

def Contract (p : SlhParams) : Prop :=
  ∃ v : Supported p, ∀ (shake : Shake) (ops : Ops p.n), Ordered ops →
    (∀ seed prf pub, checked v shake ops (RustSlhApi.newKey (engine shake v) seed prf pub) =
      some (new (engine shake v) seed prf pub)) ∧
    (∀ raw, (checked v shake ops raw).isSome ↔ raw.length = 4*p.n ∧
      raw.drop (3*p.n) = publicRoot v shake ops (raw.take p.n) ((raw.drop (2*p.n)).take p.n)) ∧
    (∀ raw sk (buf : Bytes), buf.length = RustSlhApi.cacheLen p →
      (checked v shake ops raw = some sk ↔ RustSlhApi.importBytes (4*p.n) raw = .ok sk ∧
        (Effects.prepare shake v sk buf).1.isSome)) ∧
    ∀ (h : Verify.Hashes p), Verify.HashContract h shake → ∀ bits, 32 ≤ bits →
    ∀ bytes sk cache msg (ctx dst : Bytes) random, checked v shake ops bytes = some sk →
      Effects.available shake v sk cache → ctx.length ≤ 255 →
      dst.length = RustSlh.signatureLen p →
      let sig := signature v shake sk msg ctx random
      sign v shake ops bits cache h sk msg ctx dst random = some sig.toList ∧
      Verify.verify h bits (verifyingKey sk).toList msg ctx sig.toList = true

omit ok wide hash in
theorem contract (v : Supported p) : Contract p :=
  ⟨v, fun shake ops ok => ⟨generated v shake ops ok, encoding v shake ops,
    ready v shake ops ok, fun h hash bits wide bytes sk cache msg ctx dst random =>
      signed v shake ops ok bits wide cache h hash sk msg ctx dst random bytes⟩⟩

end Dsa.Native.Slh.Construction
