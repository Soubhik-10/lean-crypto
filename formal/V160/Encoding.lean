module
import all Batteries.Data.List.Basic
public import V160.Semantics
@[expose] public section

namespace V160
open leanSphincs HashSig Sphincs

theorem frame_eq : frame contextString = Spec.FRAME := by decide +kernel

theorem parameters :
    (Spec.N, Spec.K, Spec.A, Spec.V, Spec.W, Spec.T, Spec.LAYERS, Spec.SIG) =
    (valueBytes, forsTreeCount, forsTreeHeight, chainCount, chainLength, targetSum,
      layerHeights, signatureByteCount) ∧
    (Spec.MSG_LEN, Spec.SIG, Spec.ATTEMPTS, Spec.Profile.standard.b) =
      (40, 6772, 2^32, 10) := by
  constructor <;> rfl

theorem address_eq (l t d k a b : Nat) :
    Spec.adrs l t d k a b = address l t d k a b := rfl

theorem position_eq (index layer : Nat) : Spec.position index layer = position index layer := rfl

theorem key_roundtrip (pk : PublicKey) : pk.seed ++ pk.root = pk.bytes.toList :=
  List.take_append_drop _ _

theorem message_roundtrip (r : Bytes) (pk : PublicKey) (m : Message) (hr : r.length = 20) :
    messageDigestInput r pk.seed pk.root m = r ++ pk.bytes.toList ++ Spec.FRAME ++ m.bytes.toList ∧
    (messageDigestInput r pk.seed pk.root m).drop 80 = m.bytes.toList := by
  rw [messageDigestInput, List.append_assoc r, key_roundtrip, frame_eq]
  have h : (r ++ pk.bytes.toList ++ Spec.FRAME).length = 80 := by
    rw [List.length_append, List.length_append, hr, Vector.length_toList, ← frame_eq]
    rfl
  exact ⟨rfl, h ▸ List.drop_left⟩

theorem chunks_succ (k n : Nat) (xs : Bytes) :
    chunks (k+1) n xs = xs.take n :: chunks k n (xs.drop n) := by
  simp only [chunks, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    Nat.mul_zero, List.drop_zero, List.drop_drop, Nat.mul_succ, Nat.add_comm n]

theorem flatten_chunks (k n : Nat) (xs : Bytes) :
    (chunks k n xs).flatten = xs.take (n * k) := by
  induction k generalizing xs with
  | zero => simp [chunks]
  | succ k ih =>
    rw [chunks_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, List.take_add]

theorem signature_roundtrip (s : Signature) :
    s.randomizer ++ s.forsOpenings.flatten ++ s.layer 0 ++ s.layer 1 ++ s.layer 2 =
      s.bytes.toList := by
  let xs := s.bytes.toList
  have h : xs.length = 6772 := Vector.length_toList
  unfold Signature.forsOpenings
  rw [flatten_chunks]
  change xs.take 20 ++ (xs.drop 20).take 3740 ++ (xs.drop 3760).take 904 ++
    (xs.drop 4664).take 904 ++ (xs.drop 5568).take 1204 = xs
  rw [← List.take_add, ← List.take_add, ← List.take_add, ← List.take_add]
  exact List.take_of_length_le (by omega)

theorem layer_roundtrip (s : Signature) (i : Fin 3) :
    let data := s.layer i
    data.take 4 ++ (chunks chainCount valueBytes (data.drop 4)).flatten ++
      (chunks (layerHeights.getD i 0) valueBytes (data.drop 804)).flatten = data := by
  dsimp only
  rw [flatten_chunks, flatten_chunks, ← List.take_add, show 4 + valueBytes * chainCount = 804 from rfl, ← List.take_add]
  apply List.take_of_length_le
  rw [Signature.layer, List.length_take]
  exact le_trans (min_le_left _ _) (by simp only [layerBytes, chainCount, valueBytes, Nat.mul_comm]; omega)

/- Batteries accumulates into two arrays. Prove the correspondence with the
   model's indexed reads at each complete chunk boundary. -/
private theorem push_block (n : Nat) (xs ys : Bytes) (buf : Array UInt8) (out : Array Bytes)
    (h : buf.size + xs.length = n) :
    List.toChunks.go n (xs ++ ys) buf out =
      List.toChunks.go n ys (buf ++ xs.toArray) out := by
  induction xs generalizing buf with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [List.cons_append, List.toChunks.go, ite_eq_right (by simp; omega), ih _ (by simp; omega)]
    congr 1
    apply Array.toList_inj.mp
    simp

private theorem read_blocks (n k : Nat) (xs : Bytes) (out : Array Bytes)
    (h : n * k = xs.length) (hn : 0 < n) :
    (match xs with
     | [] => out.toList
     | a :: as => List.toChunks.go n as #[a] out) = out.toList ++ chunks k n xs := by
  induction k generalizing xs out with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst xs
    simp [chunks]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [chunks_succ]
    have he : (xs.take n).length = n := by rw [List.length_take]; omega
    have ht : n * k = (xs.drop n).length := by rw [List.length_drop]; omega
    have combine : xs.take n ++ xs.drop n = xs := List.take_append_drop _ _
    generalize xs.take n = block at he combine ⊢
    generalize xs.drop n = rest at ht combine ⊢
    subst xs
    cases block with
    | nil => simp at he; omega
    | cons a as =>
      simp only [List.cons_append]
      rw [push_block n as rest #[a] out (by simpa [Nat.add_comm] using he)]
      have hb : (#[a] ++ as.toArray).size = n := by simpa [Nat.add_comm] using he
      have next := ih rest (out.push (a :: as)) ht
      cases rest with
      | nil => simpa [List.toChunks.go] using next
      | cons b bs =>
        rw [List.toChunks.go, ite_eq_left (beq_iff_eq.mpr hb)]
        simpa using next

theorem chunks_eq (xs : Bytes) (n k : Nat) (h : n * k = xs.length) (hn : 0 < n) :
    Spec.chunks xs n = chunks k n xs := by
  have eq := read_blocks n k xs #[] h hn
  cases n with
  | zero => omega
  | succ n => cases xs <;> exact eq

end V160
