module
public import Dsa.Native.Slh

@[expose] public section
namespace Dsa.Native.Slh.Wire
open LeanCrypto

abbrev Path (n : Nat) := List (Field n)
abbrev ForsPart (n : Nat) := Field n × Path n
abbrev XmssPart (n : Nat) := Path n × Path n

variable {n : Nat}

/-- The raw wire contains adjacent n-byte nodes with no tags or padding. -/
def nodes (xs : Path n) : Bytes := (xs.map Vector.toList).flatten

def read (n : Nat) (xs : Bytes) : Path n :=
  (chunks xs n).map fun bs => (parse n bs).getD (Vector.replicate n 0)

theorem read_nodes (xs : Path n) (positive : 0 < n) : read n (nodes xs) = xs := by
  unfold read nodes
  rw [chunks_flatten _ _ positive (by simp)]
  simp [List.map_map, Function.comp_def, parse_exact]

theorem nodes_length (xs : Path n) : (nodes xs).length = xs.length * n := by
  rw [nodes, fields_length _ n (by simp), List.length_map, Nat.mul_comm]

def writeFors (part : ForsPart n) : Bytes := nodes (part.1 :: part.2)
def writeXmss (part : XmssPart n) : Bytes := nodes (part.1 ++ part.2)

def readFors (n : Nat) (bs : Bytes) : ForsPart n :=
  let xs := read n bs
  (xs.headD (Vector.replicate n 0), xs.tail)

def readXmss (n : Nat) (bs : Bytes) : XmssPart n :=
  let xs := read n bs
  (xs.take (2 * n + 3), xs.drop (2 * n + 3))

private theorem rows {α : Type} (xs : List α) (enc : α → Bytes) (dec : Bytes → α)
    (stride : Nat) (positive : 0 < stride)
    (ok : ∀ x ∈ xs, (enc x).length = stride ∧ dec (enc x) = x) :
    (xs.map enc).flatten.length = xs.length * stride ∧
    (chunks (xs.map enc).flatten stride).map dec = xs := by
  have len : ∀ y ∈ xs.map enc, List.length y = stride := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (ok x hx).1
  rw [fields_length _ _ len, List.length_map, Nat.mul_comm, chunks_flatten _ _ positive len,
    List.map_map]
  exact ⟨rfl, (List.map_congr_left (g := id) fun x hx => (ok x hx).2).trans (List.map_id _)⟩

def forsStride (p : SlhParams) := (1 + p.forsHeight) * p.n
def xmssStride (p : SlhParams) := (2 * p.n + 3) * p.n + p.xmssHeight * p.n
def forsBytes (p : SlhParams) := p.forsTrees * (p.forsHeight + 1) * p.n

def payload (fs : List (ForsPart n)) (xs : List (XmssPart n)) : Bytes :=
  (fs.map writeFors).flatten ++ (xs.map writeXmss).flatten

def split (p : SlhParams) (bs : Bytes) :=
  ((chunks (bs.take (forsBytes p)) (forsStride p)).map (readFors p.n),
   (chunks (bs.drop (forsBytes p)) (xmssStride p)).map (readXmss p.n))

/-- Even an arbitrary correctly sized input is consumed exactly. The
FORS and hypertree slices contain whole rows with no trailing bytes. -/
theorem consume (p : SlhParams) (sig : Field (RustSlh.signatureLen p)) :
    let r := sig.toList.take p.n
    let rest := sig.toList.drop p.n
    let fs := rest.take (forsBytes p)
    let xs := rest.drop (forsBytes p)
    r.length = p.n ∧ fs.length = p.forsTrees * forsStride p ∧
    xs.length = p.layers * xmssStride p ∧ r ++ (fs ++ xs) = sig.toList := by
  simp only [List.take_append_drop, List.length_take, List.length_drop]
  rw [sig.length_toList]
  have sz : p.forsTrees * forsStride p = forsBytes p := by
    rw [forsStride, forsBytes, Nat.add_comm 1, Nat.mul_assoc]
  rw [sz]
  simp only [RustSlh.signatureLen, forsBytes, xmssStride, and_true]
  omega

/-- The exact signature length accounts for R, k FORS blocks and d layers.
Both parts decode in input order, including every authentication sibling. -/
theorem packet (p : SlhParams) (pos : 0 < p.n) (r : Field p.n)
    (fs : List (ForsPart p.n)) (xs : List (XmssPart p.n))
    (k : fs.length = p.forsTrees) (d : xs.length = p.layers)
    (f : ∀ v ∈ fs, v.2.length = p.forsHeight)
    (x : ∀ v ∈ xs, v.1.length = 2 * p.n + 3 ∧ v.2.length = p.xmssHeight) :
    (r.toList ++ payload fs xs).length = RustSlh.signatureLen p ∧
    split p (payload fs xs) = (fs, xs) := by
  have fp : 0 < forsStride p := Nat.mul_pos (by omega) pos
  have xp : 0 < xmssStride p := Nat.add_pos_left (Nat.mul_pos (by omega) pos) _
  have hf := rows fs writeFors (readFors p.n) (forsStride p) fp (by
    intro v hv
    simp [writeFors, nodes_length, f v hv, forsStride, Nat.add_comm, readFors, read_nodes _ pos])
  have hx := rows xs writeXmss (readXmss p.n) (xmssStride p) xp (by
    intro v hv
    have h := x v hv
    simp [writeXmss, nodes_length, xmssStride, readXmss, read_nodes _ pos, h.1, h.2,
      Nat.add_mul, List.take_left' h.1, List.drop_left' h.1])
  have size : (fs.map writeFors).flatten.length = forsBytes p := by
    rw [hf.1, k, forsBytes, forsStride, Nat.add_comm 1, Nat.mul_assoc]
  constructor
  · rw [List.length_append, Vector.length_toList, payload, List.length_append, size, hx.1, d,
      RustSlh.signatureLen, Nat.add_assoc]
    rfl
  · unfold split payload
    rw [List.take_left' size, List.drop_left' size, hf.2, hx.2]

theorem fors_shape (f : Fors (Field n)) (s : Tree.State (Field n)) (a : Nat) (targets : List Nat) :
    (f.sign s a targets).length = targets.length ∧ ∀ v ∈ f.sign s a targets, v.2.length = a := by
  simp [Fors.sign]

theorem xmss_shape (ht : Hypertree (Field n)) (size : ht.n = n)
    (d layer tree leaf : Nat) (msg : Field n) :
    let xs := ht.sign d layer tree leaf msg
    xs.length = d ∧ ∀ v ∈ xs, v.1.length = 2 * n + 3 ∧ v.2.length = ht.h := by
  induction d generalizing layer tree leaf msg with
  | zero => simp [Hypertree.sign]
  | succ d ih =>
    have bound := (digits_spec (ht.bytes msg) (by rw [ht.size]; exact ht.small)).1
    rw [ht.size, size] at bound
    simp [Hypertree.sign, Wots.sign, bound, ih]
    exact fun a b h => (ih _ _ _ _).2 (a, b) h

end Dsa.Native.Slh.Wire
