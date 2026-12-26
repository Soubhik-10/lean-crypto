module

public import Dsa.SlhWrapper

@[expose] public section
namespace Dsa.Native.Slh.Effects
open LeanCrypto Dsa.Slh Wire RustSlhApi

/-- If the contiguous rows account for the entire slice, every original byte
    is replaced. This includes the zero-length suffix after the last copy. -/
theorem copied (dst : Bytes) (rows : List Bytes) (size : dst.length = rows.flatten.length) :
    copyRows dst rows = rows.flatten := by
  induction rows generalizing dst with
  | nil => simp [copyRows, List.eq_nil_of_length_eq_zero (show dst.length = 0 from size)]
  | cons row rest ih =>
    rw [copyRows, ih, List.flatten_cons]
    simp only [List.length_drop, size, List.flatten_cons, List.length_append]
    omega

variable {p : SlhParams} (shake : Slh.Engine.Shake) (v : Slh.Engine.Supported p)
  (sk : Secret p.n)

def tree :=
  Slh.Engine.hypertree shake v (sk.toList.take p.n) ((verifyingKey sk).toList.take p.n)

/-- Return the prepared key's borrowed bytes (if any) and the final
    caller-owned buffer, independently of the return status. -/
def prepare (dst : Bytes) :=
  prepareInto p dst ((verifyingKey sk).toList.drop p.n)
    (fun _ => Cache.prepare (tree shake v sk) (p.layers-1))

theorem cache_state (dst : Bytes) :
    prepare shake v sk dst =
      (Slh.Engine.prepare shake v sk dst.length,
        if dst.length = cacheLen p then nodes (Cache.prepare (tree shake v sk) (p.layers-1)).1
        else dst) := by
  let ht := tree shake v sk
  by_cases size : dst.length = cacheLen p
  · have fills : dst.length = (nodes (Cache.prepare ht (p.layers-1)).1).length := by
      rw [nodes_length, (Cache.prepared ht (p.layers-1)).1, size]
      rfl
    have full := copied dst _ fills
    simp only [ht, tree] at full
    simp [prepare, prepareInto, Slh.Engine.prepare, tree, nodes, full, size, eq_comm]
  · simp [prepare, prepareInto, Slh.Engine.prepare, size]

/-- Imported keys can pass the size check and still fail the root check.
    This failure leaves the complete computed rows in the buffer. -/
theorem root_mismatch (dst : Bytes) (size : dst.length = cacheLen p)
    (bad : (verifyingKey sk).toList.drop p.n ≠
      ((tree shake v sk).publicRoot (p.layers-1)).toList) :
    prepare shake v sk dst =
      (none, nodes (Cache.prepare (tree shake v sk) (p.layers-1)).1) := by
  rw [cache_state, ite_eq_left size]
  unfold Slh.Engine.prepare
  dsimp only
  rw [(Cache.prepared _ _).2.1, ite_eq_right (fun h => bad h.2)]

def available : Option Bytes → Prop
  | none => True
  | some saved => ∃ dst, (prepare shake v sk dst).1 = some saved

variable (cache : Option Bytes) (msg ctx dst : Bytes)

/-- A missing write means the original destination is untouched. On success
    produce the rows with the selected signing path, then write each slice. -/
def sign (random : Field p.n) :=
  writeInto p ctx dst fun _ =>
    let pk := (verifyingKey sk).toList
    let m := frame ctx msg
    let r := Slh.Engine.randomizer (p := p) shake sk m random
    let ix := Slh.Engine.indices shake p r.toList pk m
    let parts := Slh.Engine.parts shake v (sk.toList.take p.n) (pk.take p.n) ix cache
    (r, parts.1.map writeFors, parts.2.map writeXmss)

private theorem fill (seed pk m : Bytes) (r : Field p.n) (size : dst.length = RustSlh.signatureLen p) :
    let ix := Slh.Engine.indices shake p r.toList pk m
    let parts := Slh.Engine.parts shake v seed (pk.take p.n) ix
    let rest := dst.drop p.n
    r.toList ++ (copyRows (rest.take (forsBytes p)) (parts.1.map writeFors) ++
      copyRows (rest.drop (forsBytes p)) (parts.2.map writeXmss)) =
      (Slh.Engine.raw shake v seed pk m r).toList := by
  let ix := Slh.Engine.indices shake p r.toList pk m
  let parts := Slh.Engine.parts shake v seed (pk.take p.n) ix
  have count : ix.targets.length = p.forsTrees := by simp [ix, Slh.Engine.indices]
  have len := (Slh.Engine.layout shake v seed (pk.take p.n) r ix count).1
  have shape : parts.1.length = ix.targets.length ∧
      ∀ f ∈ parts.1, f.2.length = p.forsHeight :=
    fors_shape (Slh.Engine.forest shake p.n seed (pk.take p.n) ix.tree ix.leaf)
      (Slh.Engine.hypertree shake v seed (pk.take p.n)).initial p.forsHeight ix.targets
  have fs : (parts.1.map writeFors).flatten.length = forsBytes p := by
    rw [fields_length _ (forsStride p), List.length_map, shape.1, count, Nat.mul_comm,
      forsStride, forsBytes, Nat.add_comm 1, Nat.mul_assoc]
    intro bytes hb
    obtain ⟨value, hv, rfl⟩ := List.mem_map.mp hb
    simp [writeFors, nodes_length, forsStride, shape.2 value hv, Nat.add_comm]
  change (r.toList ++ payload parts.1 parts.2).length = _ at len
  rw [payload, List.length_append, List.length_append, fs, Vector.length_toList] at len
  dsimp only
  rw [copied, copied]
  · rfl
  · rw [List.length_drop, List.length_drop, size]
    change _ = (parts.2.map writeXmss).flatten.length
    omega
  · rw [List.length_take, List.length_drop, size, fs]
    omega

/-- Both ordinary signing and signing with any successfully prepared cache
    overwrite the whole output with the owned signature for the same draw. -/
theorem sign_bytes (ok : available shake v sk cache) (random : Field p.n)
    (short : ctx.length ≤ 255) (size : dst.length = RustSlh.signatureLen p) :
    sign shake v sk cache msg ctx dst random =
      ((Slh.Engine.engine shake v).sign sk (frame ctx msg) random).toOption.map Vector.toList := by
  let seed := sk.toList.take p.n
  let pk := (verifyingKey sk).toList
  let m := frame ctx msg
  let r := Slh.Engine.randomizer (p := p) shake sk m random
  let ix := Slh.Engine.indices shake p r.toList pk m
  have ordinary :
      Slh.Engine.parts shake v seed (pk.take p.n) ix cache =
      Slh.Engine.parts shake v seed (pk.take p.n) ix := by
    cases cache with
    | none => rfl
    | some saved =>
      obtain ⟨buf, h⟩ := ok
      rw [cache_state] at h
      rw [((Slh.Engine.prepare_iff shake v sk buf.length saved).mp h).2.2.1]
      exact Slh.Engine.cached_parts shake v seed pk m r
  unfold sign writeInto
  rw [ite_eq_right (not_or.mpr ⟨Nat.not_lt.mpr short, fun ne => ne size⟩)]
  dsimp only
  rw [ordinary]
  exact congrArg some (fill shake v dst seed pk m r size)

variable {E : Type} (draw : (size : Nat) → Except E (Field size))

def randomized :=
  randomizedWrite p ctx dst draw (sign shake v sk cache msg ctx dst)

/-- The outer option counts a request separately from any output mutation.
    Neither entry point touches the caller's destination on invalid input. -/
theorem rejected (bad : 255 < ctx.length ∨ dst.length ≠ RustSlh.signatureLen p) :
    sign shake v sk cache msg ctx dst (pkSeed sk) = none ∧
    randomized shake v sk cache msg ctx dst draw = (none, none) := by
  simp [sign, writeInto, randomized, randomizedWrite, bad]

theorem failed_draw (short : ctx.length ≤ 255) (size : dst.length = RustSlh.signatureLen p)
    {e : E} (err : draw p.n = .error e) :
    randomized shake v sk cache msg ctx dst draw = (some p.n, none) := by
  simp [randomized, randomizedWrite, Nat.not_lt.mpr short, size, err]

/-- Independently compare the slice operations to the owned family API.
    The initial buffer can contain arbitrary bytes, even on success. -/
def Contract (q : SlhParams) : Prop :=
  ∀ (shake : Slh.Engine.Shake) (v : Slh.Engine.Supported q) (key : Secret q.n),
    (∀ buf, prepare shake v key buf =
      (Slh.Engine.prepare shake v key buf.length,
       if buf.length = cacheLen q then nodes (Cache.prepare (tree shake v key) (q.layers-1)).1
       else buf)) ∧
    ∀ cache, available shake v key cache → ∀ msg ctx dst : Bytes,
      ∀ {E : Type} (draw : (size : Nat) → Except E (Field size)),
      let b := Slh.Engine.engine shake v
      let owned := signRandomized b key msg ctx draw
      (sign shake v key cache msg ctx dst (pkSeed key),
        randomized shake v key cache msg ctx dst draw) =
      if 255 < ctx.length ∨ dst.length ≠ RustSlh.signatureLen q then (none, none, none)
      else ((signWithContext b key msg ctx).toOption.map Vector.toList,
        owned.1, owned.2.toOption.map Vector.toList)

theorem contract (q : SlhParams) : Contract q := by
  intro shake v key
  refine ⟨cache_state shake v key, ?_⟩
  intro cache ok msg ctx dst E draw
  by_cases bad : 255 < ctx.length ∨ dst.length ≠ RustSlh.signatureLen q
  · obtain ⟨a,b⟩ := rejected shake v key cache msg ctx dst draw bad
    simp [bad, a, b]
  · have short : ctx.length ≤ 255 := by omega
    have size : dst.length = RustSlh.signatureLen q := by omega
    have exactBytes := fun r => sign_bytes shake v key cache msg ctx dst ok r short size
    dsimp only
    rw [ite_eq_right bad, exactBytes]
    cases hr : draw q.n <;>
      simp [randomized, randomizedWrite, bad, hr, exactBytes, signWithContext, signRandomized,
        show ctx.length < 256 by omega, Slh.Engine.engine, Except.toOption, Except.map, Codec.field]

end Dsa.Native.Slh.Effects
