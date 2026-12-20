module

public import Dsa.Native.SlhTree
public import Dsa.Native.SlhLink

@[expose] public section

namespace Dsa.Native.Slh
open LeanCrypto LeanCrypto.BigEndian

/- algorithm/hash.rs. The upper 32 bits of the 96-bit tree address are zero.
The address is encoded before passing it to the opaque SHAKE primitive. -/
abbrev Word := Fin (256^4)

structure Address where
  layer : Word
  tree : Fin (256^8)
  kind : Word
  key : Word
  height : Word
  index : Word

def Address.bytes (a : Address) : Bytes :=
  encode 4 a.layer ++ ([0,0,0,0] ++ (encode 8 a.tree ++
    (encode 4 a.kind ++ (encode 4 a.key ++ (encode 4 a.height ++ encode 4 a.index)))))

theorem Address.size (a : Address) : a.bytes.length = 32 := by simp [bytes, encode]

private theorem separate {n : Nat} {x y : Fin (256^n)} {u v : Bytes}
    (eq : encode n x ++ u = encode n y ++ v) : x = y ∧ u = v := by
  obtain ⟨h, r⟩ := List.append_inj eq (by simp [encode])
  replace h := congrArg decode h
  rw [toNat_bigEndian _ _ x.isLt, toNat_bigEndian _ _ y.isLt] at h
  exact ⟨Fin.ext h, r⟩

theorem Address.injective {a b : Address} (eq : a.bytes = b.bytes) : a = b := by
  cases a
  cases b
  simp only [bytes] at eq
  obtain ⟨rfl, h₁⟩ := separate eq
  obtain ⟨rfl, h₂⟩ := separate (List.append_cancel_left h₁)
  obtain ⟨rfl, h₃⟩ := separate h₂
  obtain ⟨rfl, h₄⟩ := separate h₃
  obtain ⟨rfl, h₅⟩ := separate h₄
  congr 1
  exact (separate (u := []) (v := []) (by simpa using h₅)).1

/- algorithm.rs, indices. Retain all 64 tree bits in SHAKE-256f. -/
def index (field : Bytes) (bits : Nat) : Nat :=
  let word := field.foldl (fun x b => RustSlh.indexStep x b.toBitVec) 0
  (RustSlh.indexMask word bits).toNat

/-- The parameter audit also checks that bits is positive, as required by Rust. -/
theorem index_low_bits (field : Bytes) (bits : Nat) (h : bits ≤ 64) :
    index field bits = decode field % 2^bits := by
  have mask : ((BitVec.allOnes 64) >>> (64 - bits)).toNat = 2^bits - 1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow]
    have p : 2^bits * 2^(64-bits) = 2^64 := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_sub_right_distrib, Nat.one_mul, p]
      have := Nat.two_pow_pos (64-bits)
      omega
    · rw [Nat.sub_add_cancel (Nat.two_pow_pos bits), p]
      decide
  unfold index
  rw [SlhLink.mask_mod _ _ mask, SlhLink.index_word, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ h)]

def forsIndex (md : Bytes) (a i : Nat) : Nat :=
  (List.range' (i*a) a).foldl (fun v j =>
    (v <<< 1) ||| ((((md[j/8]?).getD 0).toNat >>> (7 - j%8)) &&& 1)) i

theorem fors_read_bound (md : Bytes) (k a i j : Nat)
    (len : md.length = (k*a + 7) / 8) (tree : i < k) (bit : j ∈ List.range' (i*a) a) :
    j/8 < md.length := by
  have hi := Nat.mul_le_mul_right a tree
  rw [Nat.succ_mul] at hi
  rw [List.mem_range'_1] at bit
  omega

/-- Each fold step appends one bit below the global tree prefix. -/
theorem fors_block (md : Bytes) (a i : Nat) : forsIndex md a i / 2^a = i := by
  unfold forsIndex
  generalize i*a = base
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← List.range'_append_1, List.foldl_append, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have push (x y : Nat) : ((x <<< 1) ||| (y &&& 1)) / 2 = x := by
      rw [Nat.or_div_two, Nat.shiftLeft_eq, Nat.and_one_is_mod, show y%2/2 = 0 by omega]
      simp
    simp only [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil, push]
    exact ih

/- algorithm/wots.rs. Only the populated prefix of the 67-byte array is read. -/
def nibbles (msg : Bytes) : List Nat :=
  msg.flatMap fun b => [b.toNat / 16, b.toNat % 16]

def checksum (msg : Bytes) : Nat :=
  (msg.map fun b => 30 - b.toNat/16 - b.toNat%16).sum

def digits (msg : Bytes) : List Nat :=
  let c := checksum msg
  nibbles msg ++ [c/256, c/16%16, c%16]

theorem checksum_bound (msg : Bytes) : checksum msg ≤ 30 * msg.length := by
  induction msg with
  | nil => simp [checksum]
  | cons b rest ih =>
    simp only [checksum, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem digits_spec (msg : Bytes) (len : msg.length ≤ 32) :
    (digits msg).length = 2 * msg.length + 3 ∧ (digits msg).length ≤ 67 ∧
    (∀ d ∈ digits msg, d ≤ 15) ∧
    256 * (checksum msg / 256) + 16 * (checksum msg / 16 % 16) + checksum msg % 16 =
      checksum msg := by
  have size : (nibbles msg).length = 2 * msg.length := by
    induction msg with
    | nil => rfl
    | cons b rest ih =>
      have := ih (by simp at len; omega)
      simp only [nibbles, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at this ⊢
      omega
  have bound := checksum_bound msg
  simp only [digits, List.length_append, List.length_cons, List.length_nil, size]
  refine ⟨trivial, by omega, ?_, by omega⟩
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hd
    have lt := b.toNat_lt
    simp at hb
    omega
  · simp at hd
    omega

variable {Node : Type}

/-- One addressed WOTS+ chain per digit. The chain key and public seed
are fixed for each leaf. -/
structure Wots (Node : Type) where
  secret : Nat → Node
  step : Nat → Nat → Node → Node
  finish : List Node → Node

namespace Wots
variable (w : Wots Node)

def walk (i first last : Nat) (x : Node) : Node :=
  (List.range' first (last-first)).foldl (fun v j => w.step i j v) x

theorem walk_split (i d : Nat) (hd : d ≤ 15) :
    w.walk i d 15 (w.walk i 0 d (w.secret i)) = w.walk i 0 15 (w.secret i) := by
  unfold walk
  rw [Nat.sub_zero, Nat.sub_zero, ← List.foldl_append,
    show List.range' d (15-d) = List.range' (0+d) (15-d) by simp,
    List.range'_append_1, Nat.add_sub_of_le hd]

def sign (msg : Bytes) : List Node :=
  (digits msg).zipIdx.map fun p => w.walk p.2 0 p.1 (w.secret p.2)

def recover (msg : Bytes) (sig : List Node) : Node :=
  w.finish (List.zipWith (fun p x => w.walk p.2 p.1 15 x) (digits msg).zipIdx sig)

def leaf (n : Nat) : Node :=
  w.finish ((List.range' 0 (2*n+3)).map fun i => w.walk i 0 15 (w.secret i))

theorem recover_sign (msg : Bytes) (len : msg.length ≤ 32) :
    w.recover msg (w.sign msg) = w.leaf msg.length := by
  obtain ⟨size, _, bound, _⟩ := digits_spec msg len
  unfold recover sign leaf
  rw [List.zipWith_map_right, List.zipWith_self, ← size, ← List.zipIdx_map_snd, List.map_map]
  exact congrArg w.finish (List.map_congr_left fun p hp =>
    w.walk_split _ _ (bound _ (List.fst_mem_of_mem_zipIdx hp)))

end Wots

/-- The low h bits survive the usize cast in Indices::ascend on a
32-bit target as well as a 64-bit target. -/
theorem ascend_leaf (tree h width : Nat) (fits : h ≤ width) :
    (tree % 2^width &&& (2^h - 1)) = tree % 2^h := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ fits)]

/-- FORS reveals one secret and an authentication path per tree. Hash
functions include the fixed seed, domain and key-pair address. -/
structure Fors (Node : Type) where
  secret : Nat → Node
  hash : Nat → Node → Node
  parent : Nat → Nat → Node × Node → Node
  finish : List Node → Node

open LeanCrypto.Merkle

namespace Fors
variable (f : Fors Node) (s : Tree.State Node) (a : Nat)

def build (target : Nat) : Tree.State Node :=
  Tree.sweep (fun i => f.hash i (f.secret i)) f.parent target true a a (target / 2^a) s

def sign (targets : List Nat) : List (Node × List Node) :=
  targets.map fun i => (f.secret i, (List.range a).map (f.build s a i).auth)

def verify (targets : List Nat) (sig : List (Node × List Node)) : Node :=
  f.finish (List.zipWith (fun i part =>
    climb Prod.mk f.parent (f.hash i part.1) i part.2) targets sig)

theorem recover (targets : List Nat) :
    f.verify targets (f.sign s a targets) =
      f.finish (targets.map fun i => (f.build s a i).stack a) := by
  unfold verify sign
  rw [List.zipWith_map_right, List.zipWith_self]
  exact congrArg f.finish (List.map_congr_left fun i _ =>
    Tree.build_climb (fun j => f.hash j (f.secret j)) f.parent i a s)

theorem root (md : Bytes) (i : Nat) :
    (f.build s a (forsIndex md a i)).stack a =
      node (fun j => f.hash j (f.secret j)) Prod.mk f.parent a i := by
  have h := (Tree.build (fun j => f.hash j (f.secret j)) f.parent (forsIndex md a i) true a s).1
  unfold build
  rw [h, fors_block]

end Fors

/-- Addressed operations at (layer, tree) in the hypertree. Node values
serialize to n bytes. Neither hash injectivity nor an inverse is required. -/
structure Hypertree (Node : Type) where
  h : Nat
  n : Nat
  small : n ≤ 32
  bytes : Node → Bytes
  size : ∀ x, (bytes x).length = n
  wots : Nat → Nat → Nat → Wots Node
  parent : Nat → Nat → Nat → Nat → Node × Node → Node
  initial : Tree.State Node

namespace Hypertree
variable (ht : Hypertree Node)

def build (layer tree target : Nat) (keep : Bool) : Tree.State Node :=
  Tree.sweep (fun i => (ht.wots layer tree i).leaf ht.n) (ht.parent layer tree) target keep
    ht.h ht.h (target / 2^ht.h) ht.initial

/-- One WOTS signature and one path per layer, in ascending order. -/
def sign : Nat → Nat → Nat → Nat → Node → List (List Node × List Node)
  | 0, _, _, _, _ => []
  | count+1, layer, tree, target, msg =>
    let built := ht.build layer tree target true
    let part := ((ht.wots layer tree target).sign (ht.bytes msg), (List.range ht.h).map built.auth)
    part :: sign count (layer+1) (tree / 2^ht.h) (tree % 2^ht.h) (built.stack ht.h)

def verify : Nat → Nat → Nat → Node → List (List Node × List Node) → Node
  | _, _, _, msg, [] => msg
  | layer, tree, target, msg, part :: rest =>
    let value := (ht.wots layer tree target).recover (ht.bytes msg) part.1
    let root := climb Prod.mk (ht.parent layer tree) value target part.2
    verify (layer+1) (tree / 2^ht.h) (tree % 2^ht.h) root rest

def publicRoot (top : Nat) : Node := (ht.build top 0 0 false).stack ht.h

/-- At the last layer the tree address is zero. Although key generation
uses leaf zero without saving a path, both traversals produce its root. -/
private theorem top_eq (layer target : Nat) (lt : target < 2^ht.h) :
    (ht.build layer 0 target true).stack ht.h = ht.publicRoot layer := by
  have root := Tree.build (fun i => (ht.wots layer 0 i).leaf ht.n) (ht.parent layer 0)
  unfold publicRoot build
  rw [(root target true ht.h ht.initial).1, (root 0 false ht.h ht.initial).1,
    Nat.div_eq_of_lt lt, Nat.zero_div]

theorem recover (above layer tree target : Nat) (msg : Node)
    (htree : tree < 2^(above * ht.h)) (hleaf : target < 2^ht.h) :
    ht.verify layer tree target msg (ht.sign (above+1) layer tree target msg) =
      ht.publicRoot (layer+above) := by
  induction above generalizing layer tree target msg with
  | _ =>
    have step := (ht.wots layer tree target).recover_sign (ht.bytes msg)
      (by rw [ht.size]; exact ht.small)
    rw [ht.size] at step
    have climb := Tree.build_climb (fun i => (ht.wots layer tree i).leaf ht.n)
      (ht.parent layer tree) target ht.h ht.initial
    rw [sign, verify]
    dsimp only
    rw [step]
    unfold build
    rw [climb]
    first
    | simp only [Nat.zero_mul, Nat.pow_zero] at htree
      have : tree = 0 := by omega
      subst tree
      rw [sign, verify]
      exact ht.top_eq _ _ hleaf
    | rename_i above ih
      rw [Nat.succ_mul, Nat.pow_add] at htree
      rw [show layer + (above+1) = layer+1+above by omega]
      exact ih _ _ _ _ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ht.h)).mpr htree)
        (Nat.mod_lt _ (Nat.two_pow_pos _))

end Hypertree

/-- Given the same H_msg output fields, verifying the generated FORS
and XMSS parts reaches the root computed by key generation. The caller
supplies addressed hash functions and the digest, so this covers either
choice of PRF_msg randomness. The list model treats parsed signature
chunks as nodes and does not assume a security property of SHAKE. -/
theorem roundtrip (ht : Hypertree Node) (f : Fors Node) (above k a : Nat)
    (md tree leaf : Bytes) (width : above * ht.h ≤ 64) (height : ht.h ≤ 64) :
    let targets := (List.range k).map (forsIndex md a)
    let t := index tree (above * ht.h)
    let i := index leaf ht.h
    let fors := f.sign ht.initial a targets
    let root := f.finish (targets.map fun j => (f.build ht.initial a j).stack a)
    let sig := ht.sign (above+1) 0 t i root
    ht.verify 0 t i (f.verify targets fors) sig = ht.publicRoot above := by
  dsimp only
  rw [f.recover, ht.recover, Nat.zero_add]
  · rw [index_low_bits _ _ width]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [index_low_bits _ _ height]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Specialize the modeled FORS and hypertree round trip to an extracted
parameter set. Addressed hash operations and the common digest remain inputs. -/
def Roundtrip (p : SlhParams) : Prop :=
  ∀ {Node : Type} (ht : Hypertree Node) (f : Fors Node) (md tree leaf : Bytes),
    ht.n = p.n → ht.h = p.xmssHeight →
    let above := p.layers - 1
    let targets := (List.range p.forsTrees).map (forsIndex md p.forsHeight)
    let t := index tree (above * ht.h)
    let i := index leaf ht.h
    let fors := f.sign ht.initial p.forsHeight targets
    let root := f.finish (targets.map fun j => (f.build ht.initial p.forsHeight j).stack p.forsHeight)
    let sig := ht.sign (above + 1) 0 t i root
    ht.verify 0 t i (f.verify targets fors) sig = ht.publicRoot above

theorem parameter_roundtrip (p : SlhParams) (bounds : p.Bounds) : Roundtrip p := by
  intro Node ht f md tree leaf _ h
  apply roundtrip
  · rw [h]
    exact bounds.2.1
  · rw [h]
    exact Nat.le_trans bounds.2.2.2.1 (by decide)

end Dsa.Native.Slh