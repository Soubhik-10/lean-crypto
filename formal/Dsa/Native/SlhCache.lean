module
public import Dsa.Native.RustSlhApi
public import Dsa.Native.SlhWire

@[expose] public section
namespace Dsa.Native.Slh.Cache
open LeanCrypto LeanCrypto.Merkle RustSlhApi Wire

variable {α : Type} (leaf : Nat → α) (parent : Nat → Nat → α × α → α) (empty : α)

/-- At level z, d levels below the root, the row contains exactly 2^d nodes. -/
def row (z d : Nat) := (List.range (2^d)).map (node leaf Prod.mk parent z)

def rows : Nat → Nat → List α
  | 0, _ => []
  | d+1, z => row leaf parent z (d+1) ++ rows d (z+1)

private theorem row_length (z d : Nat) : (row leaf parent z d).length = 2^d := by
  simp [row]

theorem size (d z : Nat) : (rows leaf parent d z).length = 2 * 2^d - 2 := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    rw [rows, List.length_append, row_length, ih, Nat.pow_succ]
    have := Nat.two_pow_pos d
    omega

private theorem read_row (z d i : Nat) (h : i < 2^d) :
    (row leaf parent z d).getD i empty = node leaf Prod.mk parent z i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by rw [row_length]; exact h)]
  simp [row]

/-- Each read is in bounds. In particular the result is independent of
the arbitrary default used to give list indexing a total meaning. -/
theorem construction (d z : Nat) :
    prepareRows parent empty d z (2^d) (row leaf parent z d) =
      (rows leaf parent d z, node leaf Prod.mk parent (z+d) 0) := by
  induction d generalizing z with
  | zero => simp [prepareRows, rows, row]
  | succ d ih =>
    have next :
        (List.range (2^d)).map (fun i => parent (z+1) i
          ((row leaf parent z (d+1)).getD (2*i) empty,
           (row leaf parent z (d+1)).getD (2*i+1) empty)) =
        row leaf parent (z+1) d := by
      apply List.map_congr_left
      intro i hi
      have lt := List.mem_range.mp hi
      rw [read_row _ _ _ _ _ _ (by rw [Nat.pow_succ]; omega),
          read_row _ _ _ _ _ _ (by rw [Nat.pow_succ]; omega), node]
    rw [prepareRows, show 2^(d+1)/2 = 2^d by rw [Nat.pow_succ]; omega, next, ih,
      rows, show z+1+d = z+(d+1) by omega]

variable {n : Nat}

private theorem slice (xs : Path n) (i : Nat) (h : i < xs.length) (default : Field n) :
    ((nodes xs).drop (i*n)).take n = (xs.getD i default).toList := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp [nodes, List.take_left' x.length_toList]
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop]
      simp only [nodes, List.map_cons, List.flatten_cons, List.drop_left' x.length_toList]
      exact ih xs (Nat.lt_of_succ_lt_succ h)

theorem siblings (leaf : Nat → Field n) (parent : Nat → Nat → Field n × Field n → Field n)
    (empty : Field n) (d z i : Nat) (hi : i < 2^d) :
    cachedPath empty d (2^d) i (nodes (rows leaf parent d z)) =
      (List.range d).map fun j => node leaf Prod.mk parent (z+j) (siblingIndex i j) := by
  induction d generalizing z i with
  | zero => rfl
  | succ d ih =>
    have valid : i ^^^ 1 < 2^(d+1) := Nat.xor_lt_two_pow hi (by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega)
    have head := row_length leaf parent z (d+1)
    have bytes : (nodes (row leaf parent z (d+1))).length = 2^(d+1)*n := by
      rw [nodes_length, head]
    rw [cachedPath, rows, slice _ _ (by rw [List.length_append, head]; omega) empty,
      parse_exact, Option.getD_some, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [head]; exact valid),
      ← List.getD_eq_getElem?_getD, read_row _ _ _ _ _ _ valid,
      show nodes (row leaf parent z (d+1) ++ rows leaf parent d (z+1)) =
        nodes (row leaf parent z (d+1)) ++ nodes (rows leaf parent d (z+1)) by simp [nodes],
      List.drop_left' bytes,
      show 2^(d+1)/2 = 2^d by rw [Nat.pow_succ]; omega,
      ih (z+1) (i/2) (by rw [Nat.pow_succ] at hi; omega),
      List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [siblingIndex]
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, siblingIndex, Nat.div_div_eq_div_mul,
        ← Nat.pow_succ', show z+1+j = z+(j+1) by omega]

variable (ht : Hypertree (Field n))

def prepare (top : Nat) :=
  prepareRows (ht.parent top 0) (ht.initial.stack 0) ht.h 0 (2^ht.h)
    ((List.range (2^ht.h)).map fun i => (ht.wots top 0 i).leaf ht.n)

theorem prepared (top : Nat) :
    (prepare ht top).1.length = 2 * 2^ht.h - 2 ∧
    (prepare ht top).2 = ht.publicRoot top ∧
    ∀ i < 2^ht.h, cachedPath (ht.initial.stack 0) ht.h (2^ht.h) i (nodes (prepare ht top).1) =
      (List.range ht.h).map (ht.build top 0 i true).auth := by
  let f := fun i => (ht.wots top 0 i).leaf ht.n
  have built := Tree.build f (ht.parent top 0)
  have eq : prepare ht top = (rows f (ht.parent top 0) ht.h 0,
      node f Prod.mk (ht.parent top 0) (0+ht.h) 0) :=
    construction f (ht.parent top 0) _ _ _
  rw [eq]
  refine ⟨size _ _ _ _, ?_, ?_⟩
  · unfold Hypertree.publicRoot Hypertree.build
    rw [(built 0 false ht.h ht.initial).1, Nat.zero_div, Nat.zero_add]
  · intro i hi
    rw [siblings _ _ _ _ _ _ hi]
    apply List.map_congr_left
    intro j hj
    unfold Hypertree.build
    rw [(built i true ht.h ht.initial).2 j (List.mem_range.mp hj)]
    simp [f]

/-- Only the final layer uses the prepared path. Lower layers supply the
same signed node to the next layer as in the ordinary traversal. -/
def sign (cache : Bytes) : Nat → Nat → Nat → Nat → Field n → List (XmssPart n)
  | 0, layer, tree, i, msg =>
    [((ht.wots layer tree i).sign (ht.bytes msg),
      cachedPath (ht.initial.stack 0) ht.h (2^ht.h) i cache)]
  | above+1, layer, tree, i, msg =>
    let b := ht.build layer tree i true
    ((ht.wots layer tree i).sign (ht.bytes msg), (List.range ht.h).map b.auth) ::
      sign cache above (layer+1) (tree / 2^ht.h) (tree % 2^ht.h) (b.stack ht.h)

theorem sign_eq (above layer tree i : Nat) (msg : Field n)
    (htree : tree < 2^(above * ht.h)) (hi : i < 2^ht.h) :
    sign ht (nodes (prepare ht (layer+above)).1) above layer tree i msg =
      ht.sign (above+1) layer tree i msg := by
  induction above generalizing layer tree i msg with
  | zero =>
    simp only [Nat.zero_mul, Nat.pow_zero] at htree
    have eq : tree = 0 := by omega
    subst tree
    rw [Nat.add_zero, sign, (prepared ht layer).2.2 _ hi, Hypertree.sign]
    rfl
  | succ above ih =>
    rw [Nat.succ_mul, Nat.pow_add] at htree
    rw [show layer+(above+1) = layer+1+above by omega, sign, Hypertree.sign]
    exact congrArg (_ :: ·) (ih _ _ _ _ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr htree)
      (Nat.mod_lt _ (Nat.two_pow_pos _)))

end Dsa.Native.Slh.Cache
