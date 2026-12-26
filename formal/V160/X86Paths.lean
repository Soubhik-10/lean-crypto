module
public import V160.X86Search
public import X86Lanes
import all V160.Openings

@[expose] public section
namespace V160.X86
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig

attribute [local irreducible] run keccak Spec.digest Spec.randomizer Spec.position
  Spec.wotsCounter Spec.digits Spec.signLayer Spec.wotsSign Spec.ATTEMPTS Spec.forsSign
  Spec.wotsPk Spec.wotsSecrets Spec.keygen Spec.secrets Spec.chain Spec.th Spec.climb
  Spec.merkle Spec.forsPkFromSig Spec.wotsPkFromSig Spec.verifyLayer Spec.verify
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-- The backend contract is confined to the permutation boundary.
    An asm-keccak build additionally requires the external Alloy hashes
    to equal the same byte-oriented Keccak function as the scalar proof. -/
def hashNodes (hash : List Bytes → List Bytes) (xs : List (Bytes × Bytes)) :=
  (hash (xs.map fun (prefixBytes,x) => prefixBytes ++ x)).map (List.take 20)

theorem hash_nodes (hash : List Bytes → List Bytes)
    (lanes : ∀ inputs, hash inputs = inputs.map keccak) (xs : List (Bytes × Bytes)) :
    hashNodes hash xs = xs.map (fun (a,x) => (keccak (a ++ x)).take 20) := by
  simp only [hashNodes, lanes, List.map_map]
  rfl

def hashParents (p : Plan) (hash : List Bytes → List Bytes)
    (xs : List (Bytes × Bytes × Bytes × Nat)) :=
  hashNodes hash (xs.map fun (a,x,y,i) => (a, parent p List.append x y i))

theorem hash_parents (p : Plan) (hp : p.valid) (hash : List Bytes → List Bytes)
    (lanes : ∀ inputs, hash inputs = inputs.map keccak)
    (xs : List (Bytes × Bytes × Bytes × Nat)) :
    hashParents p hash xs = xs.map (fun (a,x,y,i) =>
      (keccak (a ++ if i%2 = 0 then x ++ y else y ++ x)).take 20) := by
  simp only [hashParents, hash_nodes hash lanes, List.map_map, Function.comp_def, parent_order p hp]
  rfl

def chainEnd (p : Plan) (P : Bytes) (l t k i : Nat) (x : Bytes) (d : Nat) :=
  ((List.range 15).filter (fun j => d ≤ j)).foldl
    (fun v j => run (Spec.th P (Spec.adrs l t Spec.CHAIN k i (stepIndex p j)) v)) x

theorem chain_end (p : Plan) (P : Bytes) (l t k i : Nat) (x : Bytes) (d : Nat) :
    chainEnd p P l t k i x d = run (Spec.chain P l t k i x d (Spec.W-1)) := by
  rw [Spec.chain, run_foldlM, show Spec.W-1 = 15 from rfl, ← ranges, chainEnd]
  generalize he : (List.range 15).filter (fun j => decide (d ≤ j)) = js
  have small (j : Nat) (h : j ∈ js) : j < 15 := by
    rw [← he] at h
    exact List.mem_range.mp (List.mem_filter.mp h).1
  clear he
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, List.foldl_cons, step_index p j (small _ (by simp))]
    exact ih _ (fun a h => small a (List.mem_cons_of_mem _ h))

/-- Move a single step across all lane inputs before advancing the step.
    The chain index stays attached to its secret through every round. -/
def chainEnds (p : Plan) (P : Bytes) (l t k : Nat) (xs : List (Bytes × Nat)) :=
  let op := fun j (x,i) =>
    (run (Spec.th P (Spec.adrs l t Spec.CHAIN k i (stepIndex p j)) x),i)
  (rounds op xs (List.range 15)).map Prod.fst

theorem chain_ends (p : Plan) (P : Bytes) (l t k : Nat) (xs : List (Bytes × Nat)) :
    chainEnds p P l t k xs =
      xs.map (fun (x,i) => run (Spec.chain P l t k i x 0 (Spec.W-1))) := by
  rw [chainEnds, lane_steps, List.map_map]
  apply List.map_congr_left
  rintro ⟨x,i⟩ hx
  clear hx
  dsimp only [Function.comp_apply]
  rw [← chain_end p, chainEnd]
  simp
  generalize List.range 15 = js
  induction js generalizing x with
  | nil => rfl
  | cons j js ih => exact ih _

def publicLeaf (p : Plan) (P S : Bytes) (l t k : Nat) :=
  let starts := run (Spec.wotsSecrets P S l t k)
  let ends := batches p id (chainEnds p P l t k starts.zipIdx)
  run (Spec.th P (Spec.adrs l t Spec.WOTS_PK k) ends.flatten)

theorem public_leaf (p : Plan) (hp : p.valid) (P S : Bytes) (l t k : Nat) :
    publicLeaf p P S l t k = run (Spec.wotsPk P S l t k) := by
  simp only [publicLeaf, batch_order p hp, List.map_id, chain_ends, Spec.wotsPk, run_bind, run_mapM]

def keygen (p : Plan) (S : Bytes) (b : Nat) :=
  let o := run (Spec.shake256
    (Spec.TAG ++ List.replicate 8 0 ++ Spec.be 1 b ++ Spec.adrs 0 0 Spec.KEYS ++ S) (Spec.N + 32))
  let P := o.take Spec.N
  let node := Spec.treeNode P 2 0
  let leaves := (List.range (2^b)).map (publicLeaf p P S 2 0)
  let kept := run (Spec.merkle node b leaves)
  let surrogates := if b < 20 then run (Spec.secrets P S (20-b) (Spec.adrs 2 0 Spec.SURROGATE)) else []
  let root := surrogates.zipIdx.foldl (fun root (v,j) => run (node (b+j+1) 0 (root ++ v)))
    ((kept.getD b []).getD 0 [])
  (P ++ root, (⟨S,P,o.drop Spec.N,root,b,kept,surrogates⟩ : Spec.SecretKey))

theorem keygen_eq (p : Plan) (hp : p.valid) (S : Bytes) (b : Nat) :
    keygen p S b = run (Spec.keygen S b) := by
  have pk (P : Bytes) : publicLeaf p P S 2 0 = fun j => run (Spec.wotsPk P S 2 0 j) :=
    funext (public_leaf _ hp P S 2 0)
  by_cases h : b < 20 <;>
    simp only [keygen, Spec.keygen, pk, run_bind, run_mapM, run_foldlM, run_pure, h, ↓reduceIte]

/-- Lane c starts its own reader at c << 10. The path is written after
    the selected secret, with sibling z going to node slot z + 1. -/
def openLane (P S : Bytes) (t k i c : Nat) : Bytes × Bytes :=
  let keys := run (Spec.secrets P S (2^10) (Spec.adrs 0 t Spec.FORS_PRF k 0 (c*2^10)))
  let hash := Spec.forsNode P t k c
  let leaves := keys.zipIdx.map fun (x,j) => run (hash 0 j x)
  let levels := run (Spec.merkle hash 10 leaves)
  ((levels.getD 10 []).getD 0 [], keys.getD i [] ++ (path levels i 10).flatten)

def batchFors (p : Plan) (P S : Bytes) (t k : Nat) (indices : List Nat) :=
  let pairs := batches p (fun (i,c) => openLane P S t k i c) indices.zipIdx
  (run (Spec.th P (Spec.adrs 0 t Spec.FORS_ROOTS k) (pairs.map Prod.fst).flatten),
    (pairs.map Prod.snd).flatten)

theorem sign_fors (p : Plan) (hp : p.valid) (P S : Bytes) (t k : Nat) (indices : List Nat) :
    batchFors p P S t k indices = run (Spec.forsSign P S t k indices) := by
  let parts (x : Nat × Nat) := openLane P S t k x.1 x.2
  rw [batchFors, batch_order p hp, Spec.forsSign, run_bind, run_foldlM]
  have fold := fold_pairs parts indices.zipIdx [] []
  simp only [List.nil_append] at fold
  simp only [run_bind, run_pure, run_mapM, List.map_map, List.append_assoc]
  exact congrArg (fun y : Bytes × Bytes =>
    (run (Spec.th P (Spec.adrs 0 t Spec.FORS_ROOTS k) y.1), y.2)) fold.symm

def recoverFors (p : Plan) (P : Bytes) (t k : Nat) (indices : List Nat) (sig : Bytes) :=
  let inputs := (indices.zip (Spec.chunks sig ((Spec.A+1)*Spec.N))).zipIdx
  let roots := batches p (fun ((i,block),c) =>
    let hash := Spec.forsNode P t k c
    let start := run (hash 0 i (block.take Spec.N))
    run (Spec.climb hash start i (Spec.chunks (block.drop Spec.N) Spec.N))) inputs
  run (Spec.th P (Spec.adrs 0 t Spec.FORS_ROOTS k) roots.flatten)

theorem recover_fors (p : Plan) (hp : p.valid) (P : Bytes) (t k : Nat)
    (indices : List Nat) (sig : Bytes) :
    recoverFors p P t k indices sig = run (Spec.forsPkFromSig P t k indices sig) := by
  simp only [recoverFors, batch_order p hp, Spec.forsPkFromSig, run_bind, run_mapM]

def prepared (p : Plan) (sk : Spec.SecretKey) (m : Message) : Except signing.SignError Bytes := do
  let msg := m.bytes.toList
  let o := keccak (sk.prf ++ sk.P ++ Spec.FRAME ++ msg)
  let some (r,index,indices) ← pure
      (search bump (candidate sk msg) p.width Spec.ATTEMPTS (Spec.toNat (o.take Spec.N)))
    | throw .RandomizerExhausted
  let (tree,leaf) := Spec.position index 0
  let (node,fors) := batchFors p sk.P sk.S tree leaf indices
  layers p.width sk index 0 3 node (r ++ fors)

theorem prepared_eq (p : Plan) (hp : p.valid) (sk : Spec.SecretKey)
    (hb : sk.b = 10) (m : Message) :
    prepared p sk m = signDetailed sk m := by
  rw [← error_priority p.width sk hb m]
  simp only [prepared, sign, sign_fors p hp]
  rfl

def oneShot (p : Plan) (seed : Bytes) (msg : Message) :=
  prepared p (keygen p seed Spec.Profile.standard.b).2 msg

theorem one_shot (p : Plan) (hp : p.valid) (seed : Bytes) (msg : Message) :
    oneShot p seed msg =
      signDetailed (run (Spec.keygen seed Spec.Profile.standard.b)).2 msg := by
  rw [oneShot, keygen_eq p hp, prepared_eq p hp _ (keygen_top seed).1]

def recoverWindow (p : Plan) (P : Bytes) (l t k : Nat) (digits : List Nat) (nodes : List Bytes) :=
  nodes.zipIdx.map fun (node,i) =>
    (trace p nodes.length (digits.getD · 0) i).foldl
      (fun v j => run (Spec.th P (Spec.adrs l t Spec.CHAIN k i j) v)) node

theorem recover_window (p : Plan) (hp : p.valid) (P : Bytes) (l t k : Nat)
    (digits : List Nat) (nodes : List Bytes) :
    recoverWindow p P l t k digits nodes = nodes.zipIdx.map fun (node,i) =>
      run (Spec.chain P l t k i node (digits.getD i 0) (Spec.W-1)) := by
  apply List.map_congr_left
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  simp only [List.length_zipIdx] at hi
  simp only [List.getElem_zipIdx, Nat.zero_add, trace_eq p hp _ _ i hi, ranges, Spec.chain,
    run_foldlM, show Spec.W-1 = 15 from rfl]

def recoverWots (p : Plan) (P : Bytes) (l t k : Nat) (M sig : Bytes) : Option Bytes :=
  let digits := run (Spec.digits P l t k M (sig.take 4))
  if digits.sum ≠ target then none else
    let nodes := recoverWindow p P l t k digits (Spec.chunks (sig.drop 4) Spec.N)
    some (run (Spec.th P (Spec.adrs l t Spec.WOTS_PK k) nodes.flatten))

theorem recover_wots (p : Plan) (hp : p.valid) (P : Bytes) (l t k : Nat) (M sig : Bytes) :
    recoverWots p P l t k M sig = run (Spec.wotsPkFromSig P l t k M sig) := by
  simp only [recoverWots, Spec.wotsPkFromSig, run_bind, source_parameters.2.2.2, recover_window p hp]
  split <;> simp only [run_mapM, run_bind, run_map, run_pure]

def verifyLayer (p : Plan) (P : Bytes) (idx l : Nat) (M sig : Bytes) : Option Bytes := do
  let (tree,leaf) := Spec.position idx l
  let pk ← recoverWots p P l tree leaf M (sig.take (4+Spec.V*Spec.N))
  return run (Spec.climb (Spec.treeNode P l tree) pk leaf
    (Spec.chunks (sig.drop (4+Spec.V*Spec.N)) Spec.N))

theorem verify_layer (p : Plan) (hp : p.valid) (P : Bytes) (idx l : Nat) (M sig : Bytes) :
    verifyLayer p P idx l M sig = run (Spec.verifyLayer P idx l M sig) := by
  simp only [verifyLayer, recover_wots p hp, Spec.verifyLayer, run_bind]
  cases run (Spec.wotsPkFromSig _ _ _ _ _ _) <;> simp only [run_pure, run_map] <;> rfl

def verifier (p : Plan) (pk m sig : Bytes) : Bool :=
  if pk.length ≠ 40 ∨ m.length ≠ 40 ∨ sig.length ≠ 6772 then false else
    let P := pk.take 20
    let root := pk.drop 20
    let (idx,ids) := run (Spec.digest (sig.take 20) P root m)
    let (tree,leaf) := Spec.position idx 0
    let fors := recoverFors p P tree leaf ids ((sig.drop 20).take 3740)
    let s := sig.drop 3760
    match verifyLayer p P idx 0 fors (s.take 904) with
    | none => false
    | some a =>
      match verifyLayer p P idx 1 a ((s.drop 904).take 904) with
      | none => false
      | some b =>
        match verifyLayer p P idx 2 b ((s.drop 904).drop 904) with
        | none => false
        | some c => c == root

theorem verifier_eq (p : Plan) (hp : p.valid) (pk m sig : Bytes) :
    verifier p pk m sig = run (Spec.verify pk m sig) := by
  simp only [verifier, recover_fors p hp, verify_layer p hp, Spec.verify, show Spec.N = 20 from rfl,
    show Spec.MSG_LEN = 40 from rfl, show Spec.SIG = 6772 from rfl, show Spec.V = 40 from rfl,
    show Spec.K = 17 from rfl, show Spec.A = 10 from rfl, Nat.reduceMul, Nat.reduceAdd]
  split
  · rw [run_pure]
  simp only [run_bind]
  generalize run (Spec.verifyLayer _ _ 0 _ _) = a
  cases a with
  | none => simp only [run_pure]
  | some val =>
    simp only [run_bind]
    generalize run (Spec.verifyLayer _ _ 1 _ _) = b
    cases b with
    | none => simp only [run_pure]
    | some val =>
      simp only [run_bind]
      cases run (Spec.verifyLayer _ _ 2 _ _) <;> simp only [run_pure]

theorem arbitrary_slice (p : Plan) (hp : p.valid) (key msg : Source.Block 40#usize) (sig : Slice U8) :
    verify key msg sig = ok (verifier p (Source.native key.val) (Source.native msg.val)
      (Source.native sig.val)) := by
  rw [verifier_eq p hp, Source.verify_reference]

end V160.X86
