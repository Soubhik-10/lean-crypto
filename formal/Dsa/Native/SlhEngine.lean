module
public import Dsa.Native.SlhCache

@[expose] public section
namespace Dsa.Native.Slh.Engine
open LeanCrypto Dsa.Slh Wire

/-- SHAKE256 on the concatenation of all input slices. No assumption about
collisions, randomness or injectivity is needed for functional correctness. -/
abbrev Shake := Bytes → (size : Nat) → Field size

structure Supported (p : SlhParams) : Prop where
  bounds : p.Bounds
  positive : 0 < p.n
  small : p.n ≤ 32
  layers : 0 < p.layers

variable {p : SlhParams} (shake : Shake)

def address (layer tree kind key height index : Nat) : Address :=
  ⟨Fin.ofNat _ layer, Fin.ofNat _ tree, Fin.ofNat _ kind, Fin.ofNat _ key,
    Fin.ofNat _ height, Fin.ofNat _ index⟩

def node (n : Nat) (pk : Bytes) (layer tree kind key height index : Nat)
    (data : Bytes) : Field n :=
  shake (pk ++ (address layer tree kind key height index).bytes ++ data) n

def wots (n : Nat) (seed pk : Bytes) (layer tree key : Nat) : Wots (Field n) where
  secret i := node shake n pk layer tree RustSlhApi.wotsPrf key i 0 seed
  step i j v := node shake n pk layer tree RustSlhApi.wotsHash key i j v.toList
  finish ends := node shake n pk layer tree RustSlhApi.wotsPk key 0 0 (nodes ends)

def forest (n : Nat) (seed pk : Bytes) (tree leaf : Nat) : Fors (Field n) where
  secret i := node shake n pk 0 tree RustSlhApi.forsPrf leaf 0 i seed
  hash i v := node shake n pk 0 tree RustSlhApi.forsTree leaf 0 i v.toList
  parent h i lr := node shake n pk 0 tree RustSlhApi.forsTree leaf h i
    (lr.1.toList ++ lr.2.toList)
  finish roots := node shake n pk 0 tree RustSlhApi.forsRoots leaf 0 0 (nodes roots)

def hypertree (v : Supported p) (seed pk : Bytes) : Hypertree (Field p.n) where
  h := p.xmssHeight
  n := p.n
  small := v.small
  bytes := Vector.toList
  size _ := Vector.length_toList
  wots := wots shake p.n seed pk
  parent layer tree h i lr := node shake p.n pk layer tree RustSlhApi.tree 0 h i
    (lr.1.toList ++ lr.2.toList)
  initial := ⟨fun _ => Vector.replicate _ 0, fun _ => Vector.replicate _ 0⟩

/-- Secret PRF inputs are used only to generate chains. Recovery only uses
the encoded chains, public seed and addresses. -/
theorem public_recovery (v : Supported p) (seed pk : Bytes) (layer tree leaf : Nat)
    (msg : Field p.n) (sig : List (XmssPart p.n)) :
    (hypertree shake v [] pk).verify layer tree leaf msg sig =
      (hypertree shake v seed pk).verify layer tree leaf msg sig := by
  induction sig generalizing layer tree leaf msg with
  | nil => rfl
  | cons part rest ih =>
    rw [Hypertree.verify, Hypertree.verify]
    exact ih _ _ _ _

structure Indices where
  targets : List Nat
  tree : Nat
  leaf : Nat

def indices (p : SlhParams) (r pk m : Bytes) : Indices :=
  let digest := shake (r ++ pk ++ m) p.digestBytes
  let (md, tree, leaf) := RustSlhApi.fields p digest.toList
  ⟨(List.range p.forsTrees).map (forsIndex md p.forsHeight),
    index tree p.treeBits, index leaf p.xmssHeight⟩

theorem digest_split (p : SlhParams) (digest : Field p.digestBytes) :
    let (md, tree, leaf) := RustSlhApi.fields p digest.toList
    md.length = (p.forsTrees * p.forsHeight + 7) / 8 ∧
    tree.length = (p.treeBits + 7) / 8 ∧ leaf.length = (p.xmssHeight + 7) / 8 ∧
    md ++ (tree ++ leaf) = digest.toList := by
  simp only [RustSlhApi.fields, List.take_append_drop, List.length_take, List.length_drop]
  rw [digest.length_toList]
  unfold SlhParams.digestBytes SlhParams.treeBits
  simp only [and_true]
  omega

def parts (v : Supported p) (seed pk : Bytes) (ix : Indices)
    (cache : Option Bytes := none) :=
  let ht := hypertree shake v seed pk
  let f := forest shake p.n seed pk ix.tree ix.leaf
  let fs := f.sign ht.initial p.forsHeight ix.targets
  let root := f.finish (ix.targets.map fun j =>
    (f.build ht.initial p.forsHeight j).stack p.forsHeight)
  (fs, match cache with
    | none => ht.sign (p.layers - 1 + 1) 0 ix.tree ix.leaf root
    | some saved => Cache.sign ht saved (p.layers-1) 0 ix.tree ix.leaf root)

theorem layout (v : Supported p) (seed pk : Bytes) (r : Field p.n)
    (ix : Indices) (k : ix.targets.length = p.forsTrees) :
    let (fs, xs) := parts shake v seed pk ix
    (r.toList ++ payload fs xs).length = RustSlh.signatureLen p ∧
    split p (payload fs xs) = (fs, xs) := by
  unfold parts
  dsimp only
  have hf := fors_shape (forest shake p.n seed pk ix.tree ix.leaf)
    (hypertree shake v seed pk).initial p.forsHeight ix.targets
  have hx := xmss_shape (hypertree shake v seed pk) rfl (p.layers - 1 + 1) 0 ix.tree ix.leaf
  apply packet p v.positive
  · exact hf.1.trans k
  · exact (hx _).1.trans (Nat.sub_add_cancel v.layers)
  · exact hf.2
  · exact (hx _).2

def raw (v : Supported p) (seed pk m : Bytes) (r : Field p.n) :
    Field (RustSlh.signatureLen p) :=
  let ix := indices shake p r.toList pk m
  let out := parts shake v seed (pk.take p.n) ix
  ⟨(r.toList ++ payload out.1 out.2).toArray, by
    rw [List.size_toArray]
    exact (layout shake v seed (pk.take p.n) r ix (by simp [ix, indices])).1⟩

def verdict (v : Supported p) (pk m : Bytes) (sig : Field (RustSlh.signatureLen p)) : Bool :=
  let ix := indices shake p (sig.toList.take p.n) pk m
  let parsed := split p (sig.toList.drop p.n)
  let f := forest shake p.n [] (pk.take p.n) ix.tree ix.leaf
  let root := (hypertree shake v [] (pk.take p.n)).verify 0 ix.tree ix.leaf
    (f.verify ix.targets parsed.1) parsed.2
  root.toList == pk.drop p.n

theorem consistent (v : Supported p) (seed pk m : Bytes) (r : Field p.n)
    (key : pk.drop p.n = ((hypertree shake v seed (pk.take p.n)).publicRoot (p.layers-1)).toList) :
    verdict shake v pk m (raw shake v seed pk m r) = true := by
  simp only [verdict, raw, parts, Vector.toList_mk,
    List.take_left' r.length_toList, List.drop_left' r.length_toList]
  rw [(layout shake v seed (pk.take p.n) r (indices shake p r.toList pk m)
    (by simp [indices])).2]
  dsimp only
  rw [public_recovery shake v seed, key, beq_iff_eq]
  apply congrArg Vector.toList
  let ix := RustSlhApi.fields p (shake (r.toList ++ pk ++ m) p.digestBytes).toList
  exact roundtrip (hypertree shake v seed (pk.take p.n))
    (forest shake p.n seed (pk.take p.n) (index ix.2.1 p.treeBits)
      (index ix.2.2 p.xmssHeight))
    (p.layers-1) p.forsTrees p.forsHeight ix.1 ix.2.1 ix.2.2
    v.bounds.2.1 (Nat.le_trans v.bounds.2.2.2.1 (by decide))

def randomizer (sk : Secret p.n) (m : Bytes) (random : Field p.n) : Field p.n :=
  shake ((sk.toList.drop p.n).take p.n ++ random.toList ++ m) p.n

def engine (v : Supported p) :
    Dsa.Slh.Engine p.n (RustSlh.signatureLen p) (Field (RustSlh.signatureLen p)) Unit where
  root seed pub := (hypertree shake v seed.toList pub.toList).publicRoot (p.layers-1)
  sign sk m random :=
    let seed := sk.toList.take p.n
    let r := randomizer (p := p) shake sk m random
    .ok (raw shake v seed (verifyingKey sk).toList m r)
  verify pk m := verdict shake v pk.toList m
  sigs := Codec.field _
  error := ()

theorem generated_root (v : Supported p) (seed prf pub : Field p.n) :
    let sk := new (engine shake v) seed prf pub
    let pk := (verifyingKey sk).toList
    pk.drop p.n = ((hypertree shake v (sk.toList.take p.n) (pk.take p.n)).publicRoot
      (p.layers-1)).toList := by
  dsimp only
  rw [(generated_key (engine shake v) seed prf pub).1,
    List.drop_left' pub.length_toList, List.take_left' pub.length_toList]
  have first : (new (engine shake v) seed prf pub).toList.take p.n = seed.toList := by
    simp only [new, Vector.toList_mk, List.append_assoc]
    exact List.take_left' seed.length_toList
  rw [first]
  rfl

/-- Discharge the adapter's backend premise for generated keys. -/
theorem correct (v : Supported p) : Correct (engine shake v) := by
  intro seed prf pub m rand sig sign pk hp
  have same := (generated_key (engine shake v) seed prf pub).1.trans hp.symm
  injection sign with eq
  subst sig
  change verdict shake v pk.toList m _ = true
  rw [← same]
  exact consistent shake v _ _ _ _ (generated_root shake v seed prf pub)

/-- Model the exact-length guard and rejection on a mismatched public root.
Only successfully prepared cache bytes are exposed to the signer. -/
def prepare (v : Supported p) (sk : Secret p.n) (len : Nat) : Option Bytes :=
  let pk := (verifyingKey sk).toList
  let ht := hypertree shake v (sk.toList.take p.n) (pk.take p.n)
  let top := Cache.prepare ht (p.layers-1)
  if len = RustSlhApi.cacheLen p ∧ pk.drop p.n = top.2.toList then some (nodes top.1)
  else none

theorem prepare_iff (v : Supported p) (sk : Secret p.n) (len : Nat) (saved : Bytes) :
    let pk := (verifyingKey sk).toList
    let ht := hypertree shake v (sk.toList.take p.n) (pk.take p.n)
    prepare shake v sk len = some saved ↔
      len = RustSlhApi.cacheLen p ∧ pk.drop p.n = (ht.publicRoot (p.layers-1)).toList ∧
      saved = nodes (Cache.prepare ht (p.layers-1)).1 ∧ saved.length = len := by
  dsimp only
  let ht := hypertree shake v (sk.toList.take p.n) ((verifyingKey sk).toList.take p.n)
  obtain ⟨size, root, _⟩ := Cache.prepared ht (p.layers-1)
  unfold prepare
  dsimp only
  rw [root]
  split
  · rename_i h
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨h.1, h.2, rfl, ?_⟩
      rw [h.1, nodes_length, size]
      rfl
    · exact fun h => h.2.2.1.symm
  · rename_i h
    exact iff_of_false (by simp) (fun t => h ⟨t.1, t.2.1⟩)

theorem generated_ready (v : Supported p) (seed prf pub : Field p.n) :
    (prepare shake v (new (engine shake v) seed prf pub) (RustSlhApi.cacheLen p)).isSome := by
  unfold prepare
  dsimp only
  rw [(Cache.prepared _ _).2.1, generated_root shake v seed prf pub]
  simp

theorem cached_parts (v : Supported p) (seed pk m : Bytes) (r : Field p.n) :
    let ht := hypertree shake v seed (pk.take p.n)
    let ix := indices shake p r.toList pk m
    parts shake v seed (pk.take p.n) ix (some (nodes (Cache.prepare ht (p.layers-1)).1)) =
      parts shake v seed (pk.take p.n) ix := by
  let ix := indices shake p r.toList pk m
  let ht := hypertree shake v seed (pk.take p.n)
  have tree : ix.tree < 2^((p.layers-1) * ht.h) := by
    dsimp only [ix, indices]
    rw [index_low_bits _ _ v.bounds.2.1]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have leaf : ix.leaf < 2^ht.h := by
    dsimp only [ix, indices]
    rw [index_low_bits _ _ (Nat.le_trans v.bounds.2.2.2.1 (by decide))]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq := fun msg => Cache.sign_eq ht (p.layers-1) 0 ix.tree ix.leaf msg tree leaf
  simp only [Nat.zero_add] at eq
  dsimp only [parts]
  rw [eq]

/-- The cache contains contiguous fixed-width nodes. Re-parse the result
at the destination width so success also proves the exact byte count. -/
def preparedEngine (v : Supported p) (saved : Bytes) :=
  { engine shake v with
    sign := fun sk m random =>
      let pk := (verifyingKey sk).toList
      let r := randomizer (p := p) shake sk m random
      let ix := indices shake p r.toList pk m
      let out := parts shake v (sk.toList.take p.n) (pk.take p.n) ix (some saved)
      RustSlhApi.importBytes _ (r.toList ++ payload out.1 out.2) }

theorem prepared_sign (v : Supported p) (sk : Secret p.n) {len : Nat} {saved : Bytes}
    (ok : prepare shake v sk len = some saved) (m : Bytes) (random : Field p.n) :
    (preparedEngine shake v saved).sign sk m random = (engine shake v).sign sk m random := by
  rw [((prepare_iff shake v sk len saved).mp ok).2.2.1]
  simp only [preparedEngine, cached_parts]
  let sig := raw shake v (sk.toList.take p.n) (verifyingKey sk).toList m
    (randomizer (p := p) shake sk m random)
  have result : RustSlhApi.importBytes _ sig.toList = .ok sig := by
    simp [RustSlhApi.importBytes, parse_exact]
  simpa only [sig, raw, engine, Vector.toList_mk] using result

end Dsa.Native.Slh.Engine
