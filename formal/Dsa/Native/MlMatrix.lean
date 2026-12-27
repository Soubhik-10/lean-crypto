module

public import Dsa.Native.MlSampling
public import LeanCrypto.Shake

@[expose] public section
namespace Dsa.Native.MlMatrix
open LeanCrypto LeanCrypto.Shake MlSampling

variable {w : Nat} (m : Machine w) (π : State → State)
  (rho : Vector UInt8 32) (cols : Nat)

def input (index : Nat) := rho.toList ++ [(index % cols).toUInt8, (index / cols).toUInt8]

def transfer (s : State) : State := fun i =>
  m.store (m.load fun k => s ⟨8*(i.val/8)+k.val, by omega⟩) ⟨i.val%8, by omega⟩

/-- The first four words contain rho. The fifth contains column, row
    and the suffix. The high bit of word 20 terminates the rate block. -/
def pack (index : Nat) : State := transfer m fun j =>
  if j.val < 32 then byte rho.toList j.val
  else if j.val = 32 then (index % cols).toUInt8
  else if j.val = 33 then (index / cols).toUInt8
  else if j.val = 34 then 0x1f else if j.val = 167 then 0x80 else 0

def triples : Bytes → List Triple
  | a :: b :: c :: rest => (a,b,c) :: triples rest
  | _ => []

def refill (start k : Nat) (j : Fin w) : Bytes :=
  let states := fun lane : Fin w => pack m rho cols (start+lane.val)
  let block := (packedBlock m.permute states (k+1))[j.val]
  (List.finRange 168).map fun i => transfer m block ⟨i.val, by omega⟩

def scalar (index k : Nat) : Bytes :=
  (Xof.read (output .shake128 π) ⟨input rho cols index, 168*k⟩ 168).1

variable (ok : Contract m π)
include ok

theorem transfer_eq (s : State) : transfer m s = s := by
  funext i
  simp [transfer, ok.little, Nat.div_add_mod]

theorem pack_eq (index : Nat) :
    π (pack m rho cols index) =
      finish .shake128 π (update .shake128 π initial (input rho cols index)) := by
  rw [pack, transfer_eq m π ok, short_update _ _ _ (by simp [input, rate]), finish]
  congr 1
  funext i
  simp only [input, List.length_append, Vector.length_toList, List.length_cons, List.length_nil,
    xorAt, rate, byte, List.getD_eq_getElem?_getD, List.getElem?_append]
  by_cases lt : i.val < 32
  · simp [lt, show i.val ≠ 34 by omega, show i.val ≠ 167 by omega]
  simp only [lt, ↓reduceIte]
  by_cases a : i.val = 32
  · simp [a]
  by_cases b : i.val = 33
  · simp [b]
  rw [List.getElem?_eq_none (by simp; omega)]
  by_cases c : i.val = 34 <;> simp [a,b,c]

theorem refill_eq (start k : Nat) (j : Fin w) :
    refill m rho cols start k j = scalar π rho cols (start+j.val) k := by
  have next (s : State) : block π s (k+1) = block π (π s) k := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg π ih
  have reads := LeanCrypto.Shake.refill .shake128 π (input rho cols (start+j.val)) k
  simp only [rate] at reads
  simp only [refill, scalar, lane_blocks π m.permute ok.project, reads,
    next, pack_eq m π rho cols ok, transfer_eq m π ok]

/-- After k refills each active matrix entry contains precisely the accepted
    scalar prefix. Completed entries ignore later refills and inactive
    lanes in the last group perform no writes. -/
theorem matrix_eq (total start k : Nat) (j : Fin w) :
    let rounds := (List.range k).map fun r lane => triples (refill m rho cols start r lane)
    rounds.foldl (advance (min w (total-start))) (fun _ => []) j =
      if start+j.val < total then
        (((List.range k).map fun r => triples (scalar π rho cols (start+j.val) r)).flatten.filterMap
          candidate).take 256
      else [] := by
  dsimp only
  rw [matrix]
  simp only [List.map_map, Function.comp_def, refill_eq m π rho cols ok]

def selected (x86 sse avx : Bool) (kernel : Machine (laneWidth avx))
    (total i k : Nat) : List Nat :=
  if batchWidth x86 sse avx = none then
    ((List.range k).map fun r => triples (scalar π rho cols i r)).foldl (fill uniformWord) []
  else
    let width := laneWidth avx
    let start := i / width * width
    let j : Fin width := ⟨i % width, Nat.mod_lt _ (by cases avx <;> decide)⟩
    let rounds := (List.range k).map fun r lane => triples (refill kernel rho cols start r lane)
    rounds.foldl (advance (min width (total-start))) (fun _ => []) j

omit ok in
/-- Scalar and vector builds select the same prefix for every live index
    after k refills, without assuming termination of rejection sampling. -/
theorem selected_eq (x86 sse avx : Bool) (kernel : Machine (laneWidth avx))
    (valid : Contract kernel π) (total i k : Nat) (live : i < total) :
    selected π rho cols x86 sse avx kernel total i k =
      (((List.range k).map fun r => triples (scalar π rho cols i r)).flatten.filterMap
        candidate).take 256 := by
  unfold selected
  split
  · rw [refills _ _ _ (by decide), uniform, List.nil_append]
  · let width := laneWidth avx
    let j : Fin width := ⟨i % width, Nat.mod_lt _ (by cases avx <;> decide)⟩
    have index : i / width * width + j.val = i := Nat.div_add_mod' i width
    simpa only [index, live, ↓reduceIte] using
      matrix_eq kernel π rho cols valid total (i/width*width) k j

end Dsa.Native.MlMatrix
