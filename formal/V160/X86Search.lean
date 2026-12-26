module
public import LeanSphincs.SignPrepared
public import V160.X86Config

@[expose] public section
namespace V160.X86
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig

attribute [local irreducible] run keccak Spec.digest Spec.randomizer Spec.position
  Spec.wotsCounter Spec.digits Spec.signLayer Spec.wotsSign Spec.ATTEMPTS Spec.forsSign
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

/-- The checked source uses two lanes on SSE2 and four on AVX2. Hashing
    across SIMD lanes is modeled by mapping the reference hash in lane order.
    The wide permutation itself remains outside the contract. -/
def Width (w : Nat) := w = sse2 ∨ w = avx2

theorem source_parameters : sse2 = 2 ∧ avx2 = 4 ∧ shift = 20 ∧ target = Spec.T := by
  decide

variable {α : Type} (next : Nat → Nat) (probe : Nat → Option α)

def scalar : Nat → Nat → Option α
  | 0, _ => none
  | n+1, start =>
    match probe start with
    | some hit => some hit
    | none => scalar n (next start)

def vector (w start : Nat) :=
  (List.range w).map fun i => probe (next^[i] start)

def groups (w tail : Nat) : Nat → Nat → Option α
  | 0, start => scalar next probe tail start
  | n+1, start =>
    match (vector next probe w start).findSome? id with
    | some hit => some hit
    | none => groups w tail n (next^[w] start)

def search (w limit start : Nat) :=
  groups next probe w (limit % w) (limit / w) start

/-- The subtraction guard admits precisely the full groups before the
    scalar suffix. The post-increment fits u64 even on the final group. -/
theorem full_groups (w limit j : Nat) (hw : Width w) (hl : limit ≤ 2^32)
    (hj : j ≤ limit/w) :
    (w ≤ limit - j*w ↔ j < limit/w) ∧ j*w ≤ limit ∧ j*w < 2^64 ∧
      limit - (limit/w)*w = limit%w ∧ limit%w < w := by
  simp only [Width, sse2, avx2] at hw
  rcases hw with rfl | rfl <;> omega

/-- Checked before entering encode_batch. Its wrapping_add and the
    subsequent as-u32 result for each candidate preserve the same index. -/
theorem counter_lane (w limit base i : Nat) (hl : limit ≤ 2^32)
    (guard : w ≤ limit-base) (lane : i < w) :
    base+i < limit ∧ (base.toUInt32 + i.toUInt32).toNat = base+i ∧
      (base+i).toUInt32.toNat = base+i := by
  simp only [UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat']
  omega

theorem counter_inputs (w limit base : Nat) (hl : limit ≤ 2^32) (guard : w ≤ limit-base) :
    vector Nat.succ probe w base =
      (List.range w).map fun i => probe (base.toUInt32 + i.toUInt32).toNat := by
  unfold vector
  apply List.map_congr_left
  intro i hi
  rw [(counter_lane w limit base i hl guard (List.mem_range.mp hi)).2.1]
  have offset (j : Nat) : Nat.succ^[j] base = base+j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [offset]

private theorem split_scan (w tail start : Nat) :
    (match (vector next probe w start).findSome? id with
     | some hit => some hit
     | none => scalar next probe tail (next^[w] start)) =
    scalar next probe (w+tail) start := by
  induction w generalizing start with
  | zero => simp [vector]
  | succ w ih =>
    rw [Nat.succ_add, scalar]
    have v : vector next probe (w+1) start = probe start :: vector next probe w (next start) := by
      simp [vector, List.range_succ_eq_map, Function.comp_def, Function.iterate_succ_apply]
    rw [v,List.findSome?_cons,Function.iterate_succ_apply]
    simp only [id_eq]
    cases probe start with
    | some hit => rfl
    | none => exact ih _

/-- First-hit equality for any candidate predicate, including a miss
    across all groups and a hit in the last lane or scalar suffix. -/
theorem first_hit (w limit start : Nat) :
    search next probe w limit start = scalar next probe limit start := by
  have eq (n tail x : Nat) :
      groups next probe w tail n x = scalar next probe (w*n+tail) x := by
    induction n generalizing x with
    | zero => simp [groups]
    | succ n ih =>
      rw [groups, Nat.mul_succ, Nat.add_comm (w*n), Nat.add_assoc, ← split_scan]
      cases (vector next probe w x).findSome? id with
      | some hit => rfl
      | none => exact ih _
  rw [search,eq,Nat.div_add_mod]

/-- First 20 bytes of the counter hash decoded into 40 nibbles. -/
def code (p : Bytes) (l t k : Nat) (m : Bytes) (counter : Nat) :=
  let xs := run (Spec.digits p l t k m (Spec.be 4 counter))
  if xs.sum = target then some (counter,xs) else none

theorem find_encoding (w : Nat) (p : Bytes) (l t k : Nat) (m : Bytes) (limit start : Nat) :
    search Nat.succ (code p l t k m) w limit start =
      run (Spec.wotsCounter p l t k m limit start) := by
  rw [first_hit]
  induction limit generalizing start with
  | zero => rw [Spec.wotsCounter,run_pure,scalar]
  | succ n ih =>
    rw [Spec.wotsCounter,run_bind,scalar,code,target,show Spec.T = 375 from rfl]
    by_cases hit : (run (Spec.digits p l t k m (Spec.be 4 start))).sum = 375
    · simp only [hit,ite_true,run_pure]
    · simp only [hit,ite_false]; exact ih _

def bump (r : Nat) := (r+1) % 2^160

theorem randomizer_lane (start i : Nat) (fits : start < 2^160) :
    bump^[i] start = (start+i) % 2^160 := by
  induction i with
  | zero => exact (Nat.mod_eq_of_lt fits).symm
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, bump, Nat.mod_add_mod, Nat.add_assoc]

def candidate (sk : Spec.SecretKey) (m : Bytes) (r : Nat) :=
  let rho := Spec.be Spec.N r
  let (idx,indices) := run (Spec.digest rho sk.P sk.root m)
  if idx >>> shift = 0 then some (rho,idx,indices) else none

theorem find_randomizer (w : Nat) (sk : Spec.SecretKey) (hb : sk.b = 10)
    (m : Bytes) (limit start : Nat) :
    search bump (candidate sk m) w limit start = run (Spec.randomizer sk m limit start) := by
  rw [first_hit]
  induction limit generalizing start with
  | zero => rw [Spec.randomizer,run_pure,scalar]
  | succ n ih =>
    rw [Spec.randomizer,run_bind,scalar,candidate,source_parameters.2.2.1]
    let idx := (run (Spec.digest (Spec.be Spec.N start) sk.P sk.root m)).1
    have kept : (idx >>> 20 = 0) ↔ (Spec.position idx 2).2 < 2^sk.b := by
      have bound : idx < 2^30 := by
        unfold idx
        rw [Spec.digest,run_bind,run_pure]
        dsimp only
        omega
      rw [Nat.shiftRight_eq_div_pow, hb]
      unfold Spec.position
      change idx / 1048576 = 0 ↔ idx / 1024 % 1048576 < 1024
      omega
    dsimp only
    unfold idx at kept
    simp only [kept]
    split_ifs
    · rw [run_pure]
    · exact ih _

/-- Continue with the reference chain and tree semantics after the
    batched search. This isolates the effect of replacing the searches. -/
def layer (w : Nat) (sk : Spec.SecretKey) (idx j : Nat) (m : Bytes) : Option (Bytes × Bytes) := do
  let (t,k) := Spec.position idx j
  let (counter,ds) ← search Nat.succ (code sk.P j t k m) w Spec.ATTEMPTS 0
  let starts := run (Spec.wotsSecrets sk.P sk.S j t k)
  let ends := starts.zipIdx.map fun (x,i) => run (Spec.chain sk.P j t k i x 0 (ds.getD i 0))
  let sig := Spec.be 4 counter ++ ends.flatten
  if j < 2 then
    let h := Spec.LAYERS.getD j 0
    let rows := xmss sk.P sk.S j t h
    some (sig ++ (path rows k h).flatten, (rows.getD h []).getD 0 [])
  else
    some (sig ++ (path sk.kept k sk.b).flatten ++ sk.surrogates.flatten, sk.root)

private theorem layer_eq (w : Nat) (sk : Spec.SecretKey) (idx j : Nat) (m : Bytes) :
    layer w sk idx j m = run (Spec.signLayer sk idx j m) := by
  simp only [layer, find_encoding, Spec.signLayer, Spec.wotsSign, run_bind]
  cases run (Spec.wotsCounter sk.P j (Spec.position idx j).1 (Spec.position idx j).2 m Spec.ATTEMPTS 0) with
  | none => simp only [run_pure]; rfl
  | some hit =>
    rcases hit with ⟨c,ds⟩
    by_cases h : j < 2 <;> simp only [run_bind,run_pure,run_mapM,h,↓reduceIte] <;> rfl

def layers (w : Nat) (sk : Spec.SecretKey) (idx : Nat) : Nat → Nat → Bytes → Bytes →
    Except signing.SignError Bytes
  | _, 0, _, out => .ok out
  | j, n+1, node, out =>
    match layer w sk idx j node with
    | none => .error (.CounterExhausted ⟨BitVec.ofNat 8 j⟩)
    | some (sig,root) => layers w sk idx (j+1) n root (out ++ sig)

theorem layer_priority (w : Nat) (sk : Spec.SecretKey) (idx j n : Nat) (node out : Bytes) :
    layers w sk idx j n node out = remaining sk idx j n node out := by
  induction n generalizing j node out with
  | zero => rfl
  | succ n ih =>
    rw [layers, remaining, layer_eq]
    cases run (Spec.signLayer sk idx j node) with
    | none => rfl
    | some pair => exact ih _ _ _

def sign (w : Nat) (sk : Spec.SecretKey) (m : Message) : Except signing.SignError Bytes := do
  let msg := m.bytes.toList
  let o := keccak (sk.prf ++ sk.P ++ Spec.FRAME ++ msg)
  let some (r,index,indices) := search bump (candidate sk msg) w Spec.ATTEMPTS (Spec.toNat (o.take Spec.N))
    | throw .RandomizerExhausted
  let (tree,leaf) := Spec.position index 0
  let (node,fors) := run (Spec.forsSign sk.P sk.S tree leaf indices)
  layers w sk index 0 3 node (r ++ fors)

theorem error_priority (w : Nat) (sk : Spec.SecretKey) (hb : sk.b = 10) (m : Message) :
    sign w sk m = signDetailed sk m := by
  simp only [sign,signDetailed,find_randomizer w sk hb,signLayers,layer_priority]
  cases run (Spec.randomizer sk _ _ _) <;> rfl

/-- Relate the source-recognized search replacement to the translated
    scalar Rust signer on all inputs, preserving errors as well as bytes. -/
theorem scalar_sign (w : Nat) (seed : Source.Block 32#usize) (msg : Source.Block 40#usize) :
    signing.sign seed msg ⦃ out =>
      Source.signedBytes out = sign w
        (run (Spec.keygen (Source.native seed.val) Spec.Profile.standard.b)).2 (Source.messageOf msg) ⦄ := by
  apply WP.spec_mono (Source.sign_reference seed msg)
  intro out h
  rw [h,error_priority _ _ (keygen_top _).1]

end V160.X86
