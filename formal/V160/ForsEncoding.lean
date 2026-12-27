module
public import V160.Production
public import V160.ProductionFors
import all V160.Roundtrip
import all V160.Openings
import all V160.Roots
import all LeanSphincs.PublicLeaf

@[expose] public section
namespace V160.Production.Fors
open leanSphincs HashSig LeanCrypto.Merkle SharedShake.Consumers
open EthLib.Cryptography.Hash
open Batching.KeccakModel (keccak256_bytes)

set_option maxHeartbeats 850000
set_option maxRecDepth 2200
attribute [local irreducible] Spec.randomizer Spec.ATTEMPTS Spec.position V160.row run keccak Spec.forsNode Spec.th Spec.merkle Spec.secrets
  Spec.forsSign reference digest node EthLib.Cryptography.Hash.Keccak.keccak256

variable (P : Bytes) (t : Nat) (base : Vector UInt8 29) (key : UInt32)
  (seed : Vector UInt8 32) (c : Fin 17)
  (hb : base.toList = P ++ Spec.be 1 0 ++ Spec.be 8 t)

def keys :=
  run (Spec.secrets P seed.toList 1024 (Spec.adrs 0 t Spec.FORS_PRF key.toNat 0 (c.val*1024)))

def leaves :=
  (keys P t key seed c).zipIdx.map fun (x,j) => run (Spec.forsNode P t key.toNat c.val 0 j x)

include hb in
private theorem key_at (i : Nat) (hi : i < 1024) :
    (reference base key seed c i).toList = (keys P t key seed c).getD i [] := by
  let a := Spec.adrs 0 t Spec.FORS_PRF key.toNat 0 (c.val*1024)
  have adr : address base 6 key (c.val*1024).toUInt32 = P ++ a := by
    rw [reader_prefix _ _ _ _ _ _ _ hb,
      show ∀ n : Nat, n.toUInt32.toNat = n % 2^32 from fun _ => rfl,
      Nat.mod_eq_of_lt (show c.val*1024 < 2^32 by omega)]
    rfl
  have len : (P ++ a ++ seed.toList).length = 74 := by
    rw [← adr]; simp [SharedShake.Consumers.address, be32]
  rw [reference, node_bytes _ (Implementation.Shake256.read_length _ _ _), adr, keys,
    Spec.secrets, run_map, chunks_eq _ Spec.N 1024 (by rw [shake_length, Nat.mul_comm]) (by decide)]
  rw [read_at _ _ _ (by simp [chunks, hi])]
  simp only [chunks, List.getElem_map, List.getElem_range, Spec.N, Implementation.Shake256.read]
  rw [Source.run_stream _ len, List.take_drop]
  exact congrArg (List.drop (20*i)) (Source.stream_prefix LeanVM.Semantics.keccakF1600 _
    (20*i+20) (1024*20) (by omega))

include hb in
private theorem hash_at (z i : Nat) (hz : z ≤ 10) (hi : i < 2^(10-z)) (xs : Bytes) :
    (digest (treeAddress base key z (c.val*2^(10-z)+i)) xs).toList =
      run (Spec.forsNode P t key.toNat c.val z i xs) := by
  have bound : 2^(10-z) ≤ 1024 :=
    Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le 10 z)
  have small : c.val*2^(10-z)+i < 2^32 := by
    have := Nat.mul_le_mul c.isLt.le bound
    omega
  rw [(hash_bytes base key z _ xs).2, bytes, keccak256_bytes, Spec.forsNode, run_th, th, keccak]
  simp only [treeAddress, Reader.be32_bytes, hb, show ∀ n : Nat, n.toUInt32.toNat = n % 2^32 from fun _ => rfl,
    Nat.mod_eq_of_lt (show z < 2^32 by omega), Nat.mod_eq_of_lt small,
    LeanCrypto.BigEndian.encode, Spec.adrs, Spec.be, Spec.A, List.append_assoc]
  rfl

def value :=
  node (startNode (treeAddress base key) (reference base key seed c) c.val)
    Prod.mk (combine (treeAddress base key))

include hb in
private theorem value_at (z i : Nat) (hz : z ≤ 10) (hi : i < 2^(10-z)) :
    (value base key seed c z (c.val*2^(10-z)+i)).toList =
      node (fun j => (leaves P t key seed c).getD j []) (· ++ ·)
        (fun h j x => run (Spec.forsNode P t key.toNat c.val h j x)) z i := by
  unfold value
  induction z generalizing i with
  | zero =>
    have count : (keys P t key seed c).length = 1024 := (secrets_shape _ _ _ _).1
    change i < 1024 at hi
    rw [node, startNode, hash_at P t base key c hb 0 i (by decide) hi, node]
    rw [show c.val*2^(10-0)+i-c.val*1024 = i by omega, key_at P t base key seed c hb i hi]
    rw [read_at (keys P t key seed c) i _ (by omega), leaves,
      read_at _ i _ (by simp [count, hi]), List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  | succ z ih =>
    have dbl : c.val*2^(10-z) = 2*(c.val*2^(10-(z+1))) := by
      rw [show 10-z = 10-(z+1)+1 by omega, Nat.pow_succ]
      ac_rfl
    have width : 2^(10-z) = 2^(10-(z+1))*2 := by
      rw [show 10-z = 10-(z+1)+1 by omega, Nat.pow_succ]
    rw [node, combine, hash_at P t base key c hb (z+1) i hz hi, node]
    rw [show 2*(c.val*2^(10-(z+1))+i) = c.val*2^(10-z)+2*i by omega,
      Nat.add_assoc (c.val*2^(10-z)) (2*i) 1,
      ih (2*i) (by omega) (by omega), ih (2*i+1) (by omega) (by omega)]

/-- A global FORS address at height z has an even tree offset below the
root. Flipping the low bit therefore changes only the local sibling. -/
private theorem offset_sibling (i z : Nat) (hz : z < 10) :
    siblingIndex (c.val * 1024 + i) z =
      c.val * 2^(10-z) + siblingIndex i z := by
  have hp : 1024 = 2^z * 2^(10-z) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hz.le]
  have he : c.val * 2^(10-z) = 2 * (c.val * 2^(9-z)) := by
    rw [show 10-z = 9-z+1 by omega, Nat.pow_succ]
    ac_rfl
  have hd : (c.val * 1024 + i) / 2^z = c.val * 2^(10-z) + i / 2^z := by
    rw [hp, ← Nat.mul_assoc, Nat.mul_comm c.val, Nat.mul_assoc, Nat.mul_add_div (by positivity)]
  rw [siblingIndex, siblingIndex, hd, he]
  generalize c.val * 2^(9-z) = b
  generalize i / 2^z = j
  have hq : ((2*b+j) ^^^ 1)/2 = b+(j ^^^ 1)/2 := by simp [Nat.xor_div_two]; omega
  have hr : ((2*b+j) ^^^ 1)%2 = 1 ↔ (j ^^^ 1)%2 = 1 := by
    rw [Nat.xor_mod_two_eq_one, Nat.xor_mod_two_eq_one]
    omega
  omega

/-- Keep the eleven written slots in order, beginning with the secret. -/
noncomputable def serialize (lane : Lane) : Bytes × Bytes :=
  ((lane.stack 10).toList, (lane.opening 0).toList ++
    ((List.range 10).map fun z => (lane.opening (z+1)).toList).flatten)

def group (k : Kernel) (trees : Fin k.nodes → Fin 17)
    (chosen : Fin 17 → Fin 1024) (s : Fin k.nodes → Lane) :=
  let targets := fun i => (trees i).val*1024 + (chosen (trees i)).val
  (List.range 1024).foldl (push k ⟨0,(partial_batches k).2.2.2.1⟩
    (fun j => (trees j).val) targets (fun _ => treeAddress base key)
    (fun j => shared base key seed (trees j))) s

include hb in
private theorem in_row (z i : Nat) (hz : z ≤ 10) (hi : i < 2^(10-z)) :
    let rows := run (Spec.merkle (Spec.forsNode P t key.toNat c.val) 10 (leaves P t key seed c))
    (value base key seed c z (c.val*2^(10-z)+i)).toList = (rows.getD z []).getD i [] := by
  have len : (keys P t key seed c).length = 1024 := (secrets_shape _ _ _ _).1
  have count : (leaves P t key seed c).length = 2^10 := by simp [leaves, len]
  dsimp only
  rw [value_at P t base key seed c hb _ _ hz hi, get_row _ _ _ _ hz, row_node]
  rw [row_len, count, ← Nat.pow_sub_mul_pow 2 hz, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact hi

include hb in
private theorem serialized_lane (k : Kernel) (trees : Fin k.nodes → Fin 17)
    (chosen : Fin 17 → Fin 1024) (s : Fin k.nodes → Lane) (i : Fin k.nodes) :
    serialize (group base key seed k trees chosen s i) =
      V160.opening P seed.toList t key.toNat (chosen (trees i)).val (trees i).val := by
  let targets := fun j => (trees j).val*1024 + (chosen (trees j)).val
  have ht : targets i / 2^10 = (trees i).val := by dsimp [targets]; omega
  obtain ⟨root, secret, siblings⟩ := tree k ⟨0,(partial_batches k).2.2.2.1⟩ trees targets
    (fun _ => treeAddress base key) base key seed s i ht
  let rows := run (Spec.merkle (Spec.forsNode P t key.toNat (trees i).val) 10
    (leaves P t key seed (trees i)))
  let out := group base key seed k trees chosen s i
  have first : (out.stack 10).toList = (rows.getD 10 []).getD 0 [] := by
    have eq := in_row P t base key seed (trees i) hb 10 0 le_rfl (by decide)
    simp only [Nat.sub_self, pow_zero, Nat.mul_one, Nat.add_zero] at eq
    exact (congrArg Vector.toList root).trans eq
  have head : (out.opening 0).toList =
      (keys P t key seed (trees i)).getD (chosen (trees i)).val [] := by
    rw [show targets i - (trees i).val*1024 = (chosen (trees i)).val by simp [targets]] at secret
    exact (congrArg Vector.toList secret).trans (key_at _ _ _ _ _ _ hb _ (Fin.isLt _))
  have pathEq : ((List.range 10).map fun z => (out.opening (z+1)).toList) =
      V160.path rows (chosen (trees i)).val 10 := by
    apply List.map_congr_left
    intro z hz
    have h := List.mem_range.mp hz
    have eq := siblings z h
    rw [show targets i = (trees i).val*1024 + (chosen (trees i)).val from rfl,
      offset_sibling (trees i) _ z h] at eq
    exact (congrArg Vector.toList eq).trans
      (in_row P t base key seed (trees i) hb z _ h.le (sibling_in_range _ _ _ h (Fin.isLt _)))
  exact Prod.ext first (congrArg₂ (· ++ ·) head (congrArg List.flatten pathEq))

abbrev Choices := Fin 17 → Fin 1024

def indices (chosen : Choices) := List.ofFn fun i => (chosen i).val

/-- Tree c occupies lane c % w of its complete group. A final short
group uses the one-lane serial traversal with the same global tree number. -/
noncomputable def part (k : Kernel) (chosen : Choices) (s : Fin 17 → Lane) (c : Fin 17) :=
  let first := k.nodes * (c.val / k.nodes)
  if h : first + k.nodes ≤ 17 then
    let trees : Fin k.nodes → Fin 17 := fun j => ⟨first + j.val, by omega⟩
    let lane : Fin k.nodes := ⟨c.val % k.nodes, Nat.mod_lt _ (partial_batches k).2.2.2.1⟩
    serialize (group base key seed k trees chosen (fun j => s (trees j)) lane)
  else
    serialize (group base key seed .scalar (fun _ => c) chosen (fun _ => s c) ⟨0,by decide⟩)

include hb in
private theorem part_eq (k : Kernel) (chosen : Choices) (s : Fin 17 → Lane) (c : Fin 17) :
    part base key seed k chosen s c =
      V160.opening P seed.toList t key.toNat (chosen c).val c.val := by
  unfold part
  dsimp only
  split
  · rw [serialized_lane _ _ _ _ _ hb]
    simp only [Nat.div_add_mod, Fin.eta]
  · exact serialized_lane _ _ _ _ _ hb _ _ _ _ _

noncomputable def encode (k : Kernel) (chosen : Choices) (s : Fin 17 → Lane) :=
  let parts := List.ofFn (part base key seed k chosen s)
  let roots := (parts.map Prod.fst).flatten
  (run (Spec.th P (Spec.adrs 0 t Spec.FORS_ROOTS key.toNat) roots),
    (parts.map Prod.snd).flatten)

private theorem spec_parts (ns : List Nat) :
    let f := fun x : Nat × Nat => V160.opening P seed.toList t key.toNat x.1 x.2
    let parts := ns.zipIdx.map f
    run (Spec.forsSign P seed.toList t key.toNat ns) =
      (run (Spec.th P (Spec.adrs 0 t Spec.FORS_ROOTS key.toNat) (parts.map Prod.fst).flatten),
        (parts.map Prod.snd).flatten) := by
  intro f parts
  dsimp only [parts]
  rw [Spec.forsSign, run_bind, run_foldlM]
  have fold := fold_pairs f ns.zipIdx [] []
  simp only [List.nil_append] at fold
  simp only [run_bind, run_pure, run_mapM, List.append_assoc]
  simp only [List.map_map, Function.comp_def]
  exact congrArg (fun y : Bytes × Bytes =>
    (run (Spec.th P (Spec.adrs 0 t Spec.FORS_ROOTS key.toNat) y.1), y.2)) fold

include hb in
theorem encode_eq (k : Kernel) (chosen : Choices) (s : Fin 17 → Lane) :
    encode P t base key seed k chosen s =
      run (Spec.forsSign P seed.toList t key.toNat (indices chosen)) := by
  let f := fun x : Nat × Nat => V160.opening P seed.toList t key.toNat x.1 x.2
  have layout : List.ofFn (part base key seed k chosen s) =
      (indices chosen).zipIdx.map f := by
    apply List.ext_getElem
    · simp [indices]
    intro i hi _
    simp only [indices, List.getElem_ofFn, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, f]
    exact part_eq _ _ _ _ _ hb _ _ _ _
  simp only [encode, layout, spec_parts, f]

include hb in
theorem encoded_length (k : Kernel) (chosen : Choices) (s : Fin 17 → Lane) :
    (encode P t base key seed k chosen s).2.length = 3740 := by
  rw [encode_eq _ _ _ _ _ hb]
  refine (fors_roundtrip _ _ _ _ _ ?_ ?_).1
  · simp [indices, Spec.K]
  · intro i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    exact (chosen j).isLt

def selectLeaves (ns : List Nat) : Choices :=
  fun i => ⟨ns.getD i.val 0 % 1024, Nat.mod_lt _ (by decide)⟩

private theorem selected_indices (ns : List Nat) (hn : ns.length = Spec.K)
    (hi : ∀ n ∈ ns, n < 2^Spec.A) : indices (selectLeaves ns) = ns := by
  apply List.ext_getElem
  · simp [indices, hn, Spec.K]
  intro i _ h
  simp only [indices, List.getElem_ofFn, selectLeaves, read_at ns i _ h]
  exact Nat.mod_eq_of_lt (hi _ (List.getElem_mem h))

def treePrefix (p : Bytes) (ht : p.length = 20) (t : Nat) : Vector UInt8 29 :=
  ⟨(p ++ Spec.be 1 0 ++ Spec.be 8 t).toArray, by simp [ht, Spec.be]⟩

variable {k : Kernel}

/-- Specialize the signer at the selected message and node widths. The two
searches keep their original limits, lane order and detailed errors. -/
noncomputable def grouped (p : Plan k) (sk : Spec.SecretKey) (m : Message)
    (hp : sk.P.length = 20) (s : Fin 17 → Lane) : Except lean_sphincs.v160.signing.SignError Bytes := do
  let msg := m.bytes.toList
  let o := execute p (Spec.keccak256 (sk.prf ++ sk.P ++ Spec.FRAME ++ msg))
  let some (r,idx,ns) := scan k sk msg (Spec.ATTEMPTS%k.messages) (Spec.ATTEMPTS/k.messages)
      (Spec.toNat (o.take Spec.N)) | throw .RandomizerExhausted
  let (t,leaf) := Spec.position idx 0
  let (node,signature) := encode sk.P t (treePrefix sk.P hp t) leaf.toUInt32 seed k (selectLeaves ns) s
  X86.layers k.nodes sk idx 0 3 node (r ++ signature)

theorem grouped_eq (p : Plan k) (sk : Spec.SecretKey) (m : Message)
    (hp : sk.P.length = 20) (hr : sk.root.length = 20) (h : sk.b = 10)
    (secret : sk.S = seed.toList) (s : Fin 17 → Lane) :
    grouped seed p sk m hp s = sign p sk m := by
  simp only [grouped, sign, first_candidate k sk _ _ _ (by simp [hp, hr])
    (show m.bytes.toList.length = 40 from Vector.length_toList) h]
  cases foundIt : run (Spec.randomizer sk _ _ _) with
  | none => rfl
  | some hit =>
    obtain ⟨r,idx,ns⟩ := hit
    have hd := (V160.found _ _ _ _ _ _ _ foundIt).2.1
    obtain ⟨_, count, limits⟩ := V160.bounds _ _ _ _ _ _ hd
    have cast : (Spec.position idx 0).2.toUInt32.toNat = (Spec.position idx 0).2 := by
      have small : (Spec.position idx 0).2 < 2^32 := by
        unfold Spec.position
        change (idx / 2^0) % 32 < 2^32
        omega
      exact Nat.mod_eq_of_lt small
    have baseEq (t : Nat) : (treePrefix sk.P hp t).toList = sk.P ++ Spec.be 1 0 ++ Spec.be 8 t := by
      simp [treePrefix, Vector.toList]
    simp only [encode_eq _ _ _ _ _ (baseEq _), execute_eq, selected_indices ns count limits, cast, secret]

open Aeneas Aeneas.Std Result lean_sphincs.v160
open Source (Block native signedBytes messageOf)

/-- One-shot, cached and pool entries use the ordered FORS result on
every hit. A miss returns before a FORS reader is needed. -/
theorem shared_entries (p : Plan k) (pool : Bool) (raw : Block 32#usize)
    (key : signing.SigningKey) (msg : Block 40#usize) (s : Fin 17 → Lane)
    (formed : signing.SigningKey.from_seed raw = ok key) :
    let sk := sharedKey p raw
    let seed : _root_.Vector UInt8 32 := ⟨(native raw.val).toArray, by simp [native]⟩
    ∃ hp : sk.P.length = 20,
      let answer := grouped seed p sk (messageOf msg) hp s
      (signing.sign raw msg ⦃ out => signedBytes out = answer ⦄) ∧
      (entry pool key msg ⦃ out => signedBytes out = answer ⦄) := by
  intro sk seed
  have fields := keygen_fields seed
  have eq : sk = (run (Spec.keygen seed.toList Spec.Profile.standard.b)).2 := by
    simp only [sk, shared_key, keygen, execute_eq, seed, _root_.Vector.toList]
  obtain ⟨_, _, hp, hr, _, h, _, secret⟩ := fields
  rw [← eq] at hp hr h secret
  refine ⟨hp, ?_⟩
  simp only [grouped_eq _ _ _ _ hp hr h secret]
  exact shared_sign p pool raw key msg formed

end V160.Production.Fors
