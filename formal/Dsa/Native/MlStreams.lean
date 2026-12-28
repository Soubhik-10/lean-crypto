module
public import Dsa.Native.MlMatrix

@[expose] public section
namespace Dsa.Native.MlStreams
open LeanCrypto LeanCrypto.Shake MlComposition MlVerdict Dsa.Ml.Wrapper
open MlSampling (draw nibbles etaSpec)
open Dsa.Ml.Arithmetic (q)

variable {p : MlParams} (π : State → State)

/-- Only read counts are supplied. Matrix lanes may finish on different refills. -/
structure Reads (p : MlParams) where
  matrix : Field 32 → Fin p.k → Fin p.ell → Nat
  eta : Bytes → UInt16 → Nat
  positions : Bytes → Nat

def shake (bs : Bytes) (n : Nat) : Field n :=
  ⟨(output .shake256 π bs n).toArray, by simp [output_length]⟩

def nonceBytes (n : UInt16) : Bytes := [n.toNat.toUInt8, (n.toNat / 256).toUInt8]

theorem little_endian (n : UInt16) :
    MlWire.value 8 ((nonceBytes n).map UInt8.toNat) = n.toNat := by
  have h := n.toBitVec.isLt
  change n.toNat < 65536 at h
  simpa [nonceBytes, Nat.mod_eq_of_lt (show n.toNat / 256 < 256 by omega)] using MlSampling.nonce n

def matrixWords (rho : Field 32) (i : Fin p.k) (j : Fin p.ell) (k : Nat) :=
  ((List.range k).map fun r =>
    MlMatrix.triples (MlMatrix.scalar π rho p.ell (i.val*p.ell+j.val) r)).flatten.filterMap
      MlSampling.candidate

def etaBlocks (seed : Bytes) (n : UInt16) (k : Nat) :=
  (List.range k).map fun r =>
    (Xof.read (output .shake256 π) ⟨seed ++ nonceBytes n, 136*r⟩ 136).1

def etaWords (seed : Bytes) (n : UInt16) (eta k : Nat) :=
  ((etaBlocks π seed n k).flatten.flatMap nibbles).filterMap (etaSpec eta)

def signs (bs : Bytes) := MlWire.value 8 ((output .shake256 π bs 8).map UInt8.toNat)
def positions (bs : Bytes) (k : Nat) :=
  (Xof.read (output .shake256 π) ⟨bs, 8⟩ k).1

def challenge (bs : Bytes) (tau k : Nat) :=
  draw (256-tau) tau (signs π bs) (fun _ => 0) (positions π bs k)

def maskWords (seed : Field 64) (n : UInt16) (w : Nat) :=
  let bytes := output .shake256 π (seed.toList ++ nonceBytes n) (32*w)
  (MlWire.digits w 256 (MlWire.value 8 (bytes.map UInt8.toNat))).map
    fun x => (q + 2^(w-1) - x) % q

/-- Unused defaults totalize the existing interfaces. The readback lemmas below
    prove that no default contributes to any completed polynomial. -/
def poly (xs : List Nat) : Poly := fun j => Fin.ofNat 8380417 (xs[j.val]?.getD 0)
def rhoBytes (xs : List Nat) : Field 32 :=
  Vector.ofFn fun i => (xs[i.val]?.getD 0).toUInt8

def mask : Mask := fun seed n gamma => poly (maskWords π seed n (gamma.log2 + 1))

variable (r : Reads p)

def source : Source p where
  shake := shake π
  matrix xs i j :=
    let rho := rhoBytes xs
    poly ((matrixWords π rho i j (r.matrix rho i j)).take 256)
  eta seed nonce eta := poly ((etaWords π seed nonce.toUInt16 eta
    (r.eta seed nonce.toUInt16)).take 256)
  challenge bs tau := fun k =>
    Fin.ofNat 8380417 (((challenge π bs tau (r.positions bs)).getD (fun _ => 0)) k.val)

/-- A finite successful prefix for each sampler argument. There is no assumption
    about coefficients, the distribution of draws, or a fixed rejection bound. -/
structure Enough : Prop where
  matrix : ∀ rho i j, 256 ≤ (matrixWords π rho i j (r.matrix rho i j)).length
  eta : ∀ seed n, 256 ≤ (etaWords π seed n p.eta (r.eta seed n)).length
  positions : ∀ bs, (challenge π bs p.tau (r.positions bs)).isSome

private theorem readback (xs : List Nat) (len : xs.length = 256)
    (bound : ∀ x ∈ xs, x < q) : List.ofFn (fun i => (poly xs i).val) = xs := by
  apply List.ext_getElem
  · rw [List.length_ofFn, len]
  intro i hi hj
  rw [List.getElem_ofFn]
  simp only [poly, List.getElem?_eq_getElem hj, Option.getD_some]
  exact Nat.mod_eq_of_lt (bound _ (List.getElem_mem hj))

private theorem layoutOf (profile : Profile p) : MlSampling.Layout p := by
  rcases profile with rfl|rfl
  · exact MlSampling.sampling44.1
  · exact MlSampling.sampling65.1

theorem matrix_input (rho : Field 32) (i : Fin p.k) (j : Fin p.ell) :
    MlMatrix.input rho p.ell (i.val*p.ell+j.val) =
      rho.toList ++ [j.val.toUInt8, i.val.toUInt8] := by
  obtain ⟨row,col,_⟩ := MlSampling.address i.val j.val p.ell j.isLt
  rw [MlMatrix.input, row, col]

theorem matrix_read (ok : Enough π r) (rho : Field 32) (i : Fin p.k) (j : Fin p.ell)
    (x86 sse avx : Bool) (kernel : Machine (laneWidth avx)) (valid : Contract kernel π) :
    MlMatrix.selected π rho p.ell x86 sse avx kernel (p.k*p.ell)
      (i.val*p.ell+j.val) (r.matrix rho i j) =
      List.ofFn (fun k => ((source π r).matrix (rho.toList.map UInt8.toNat) i j k).val) := by
  have bytes : rhoBytes (rho.toList.map UInt8.toNat) = rho := by
    ext k hk
    simp [rhoBytes]
  have live : i.val*p.ell+j.val < p.k*p.ell := by
    have h := Nat.mul_le_mul_right p.ell (show i.val+1 ≤ p.k from i.isLt)
    rw [Nat.succ_mul] at h
    omega
  rw [MlMatrix.selected_eq _ _ _ _ _ _ _ valid _ _ _ live]
  simp only [source, bytes]
  symm
  apply readback
  · exact (List.length_take.trans (Nat.min_eq_left (ok.matrix rho i j)))
  intro x hx
  obtain ⟨t,_,hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hx)
  simp only [MlSampling.candidate] at hit
  split at hit <;> grind

theorem eta_read (profile : Profile p) (ok : Enough π r) (seed : Bytes) (n : Nat) :
    ((etaBlocks π seed n.toUInt16 (r.eta seed n.toUInt16)).map (·.flatMap nibbles)).foldl
      (MlSampling.fill (MlSampling.etaWord p.eta)) [] =
    List.ofFn (fun k => ((source π r).eta seed n p.eta k).val) := by
  rw [MlSampling.eta_stream _ (layoutOf profile).1]
  symm
  apply readback
  · exact (List.length_take.trans (Nat.min_eq_left (ok.eta seed n.toUInt16)))
  intro x hx
  obtain ⟨t,_,hit⟩ := List.mem_filterMap.mp (List.mem_of_mem_take hx)
  unfold etaSpec at hit
  split at hit <;> split at hit <;> cases hit <;> exact Nat.mod_lt _ (by decide)

theorem mask_read (profile : Profile p) (seed : Field 64) (n : UInt16) :
    let w := p.gammaBits+1
    let bytes := (output .shake256 π (seed.toList ++ nonceBytes n) (32*w)).map UInt8.toNat
    (bytes.length = 576 ∨ bytes.length = 640) ∧
      (MlWire.unpackLoop w 256 0 0 bytes).map (List.map fun x => (q + 2^(w-1) - x) % q) =
        some (List.ofFn fun k => (mask π seed n (2^p.gammaBits) k).val) := by
  intro w bytes
  have len : bytes.length = 32*w := by simp [bytes, output_length]
  have valid : w = 18 ∨ w = 20 := (layoutOf profile).2.1
  refine ⟨by omega, ?_⟩
  have width : Nat.log2 (2^p.gammaBits) + 1 = w := by
    rcases profile with rfl|rfl <;> decide
  simp only [mask, width]
  rw [(MlSampling.mask_stream _ valid _ len).2]
  congr 1
  symm
  apply readback
  · simp [maskWords, MlWire.digits_length]
  intro x hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ (by decide)

/-- Every position byte, including a rejected one, advances the same reader.
    Position zero starts immediately after the eight sign bytes. -/
theorem next_position (bs : Bytes) (k : Nat) :
    output .shake256 π bs 8 ++ positions π bs k = output .shake256 π bs (8+k) ∧
      positions π bs k ++ (Xof.read (output .shake256 π) ⟨bs,8+1*k⟩ 1).1 =
        positions π bs (k+1) := by
  rw [Nat.one_mul]
  refine ⟨?_, (read_append .shake256 π ⟨bs,8⟩ k 1).1⟩
  simpa [positions, Xof.read] using (read_append .shake256 π ⟨bs,0⟩ 8 k).1

theorem challenge_read (profile : Profile p) (ok : Enough π r) (bs : Bytes) :
    ∃ a, challenge π bs p.tau (r.positions bs) = some a ∧
      MlSampling.challenge (256-p.tau) (fun _ => 0) (positions π bs (r.positions bs))
        (MlWire.digits 1 p.tau (signs π bs)) = some a ∧
      ∀ k, ((source π r).challenge bs p.tau k).val = a k.val := by
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp (ok.positions bs)
  have fits := (layoutOf profile).2.2.1
  refine ⟨a,h,?_,?_⟩
  · exact (MlSampling.challenge_bytes _ fits _ _ (output_length .shake256 π bs 8)).2.2.symm.trans h
  · intro k
    simp only [source,h,Option.getD_some]
    exact Nat.mod_eq_of_lt (MlSampling.draw_canonical _ _ _ _ fits h _)

theorem streams (profile : Profile p) (ok : Enough π r) :
    MlSampling.Streams (source π r) := by
  refine ⟨fun seed n => ⟨_, eta_read π r profile ok seed n⟩, ?_⟩
  intro bs
  obtain ⟨a,h,_,eq⟩ := challenge_read π r profile ok bs
  exact ⟨_,_,a,h,eq⟩

/-- Extra candidates can be arbitrary, including more rejections. -/
theorem filled_suffix {α : Type} (f : α → Option Nat) (xs ys : List α)
    (done : 256 ≤ (xs.filterMap f).length) :
    ((xs ++ ys).filterMap f).take 256 = (xs.filterMap f).take 256 := by
  rw [List.filterMap_append, List.take_append_of_le_length done]

theorem draw_suffix (xs ys : Bytes) (i left word : Nat) (a b : MlSampling.Poly)
    (done : draw i left word a xs = some b) : draw i left word a (xs ++ ys) = some b := by
  induction xs generalizing i left word a with
  | nil =>
    rw [MlSampling.draw] at done
    split at done
    · subst left; cases ys <;> simpa [MlSampling.draw] using done
    · cases done
  | cons x xs ih =>
    rw [List.cons_append,MlSampling.draw]
    rw [MlSampling.draw] at done
    split at done <;> simp only [*, ↓reduceIte]
    split at done <;> simp only [*, ↓reduceIte] <;> exact ih _ _ _ _ done

theorem matrix_suffix (ok : Enough π r) (rho : Field 32) (i : Fin p.k) (j : Fin p.ell)
    (extra : Nat) :
    (matrixWords π rho i j (r.matrix rho i j + extra)).take 256 =
      (matrixWords π rho i j (r.matrix rho i j)).take 256 := by
  unfold matrixWords
  rw [List.range_add,List.map_append,List.flatten_append]
  exact filled_suffix _ _ _ (ok.matrix rho i j)

theorem eta_suffix (ok : Enough π r) (seed : Bytes) (n : UInt16) (extra : Nat) :
    (etaWords π seed n p.eta (r.eta seed n + extra)).take 256 =
      (etaWords π seed n p.eta (r.eta seed n)).take 256 := by
  unfold etaWords etaBlocks
  rw [List.range_add,List.map_append,List.flatten_append,List.flatMap_append]
  exact filled_suffix _ _ _ (ok.eta seed n)

theorem challenge_suffix (ok : Enough π r) (bs : Bytes) (extra : Nat) :
    challenge π bs p.tau (r.positions bs + extra) = challenge π bs p.tau (r.positions bs) := by
  obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp (ok.positions bs)
  rw [h]
  unfold challenge positions
  rw [← (read_append .shake256 π ⟨bs,8⟩ (r.positions bs) extra).1]
  exact draw_suffix _ _ _ _ _ _ _ h

/-- The same stream source is used in expansion, the trial, the public verifier
    on arbitrary inputs, and verification of an arbitrary successful native sign. -/
def Composed (p : MlParams) : Prop :=
  ∃ profile : Profile p, ∀ (π : State → State) (r : Reads p), Enough π r →
    ∀ (t : MlTransform.Target) (seed random : Field 32) (vk : Key p) (msg ctx out raw : Bytes)
      (trial : Nat),
    let s := source π r
    let m := mask π
    let op := ops t s
    let sk := secret profile t s seed
    let pk := key profile t s seed
    let rep := mu op pk (frame ctx msg)
    let nonceSeed := s.shake (maskInput sk.key random rep) 64
    let e := engine profile t s m
    (reimport t s pk = (encoded t s seed).2 ∧ (encoded t s seed).2.2.2 = s.shake pk.toList 64) ∧
    Signing.trial (primitives profile t s m) sk pk rep nonceSeed trial =
      candidate profile t s seed (frame ctx msg) (masks p m nonceSeed trial) ∧
    (verify e p (tail op) (vk,vk) msg ctx raw = true ↔ fips op vk msg ctx raw) ∧
    (Signing.native (primitives profile t s m) sk pk msg ctx random out = (.ok (),raw) →
      verify e p (tail op) (pk,pk) msg ctx raw = true)

private theorem composed (profile : Profile p) : Composed p := by
  refine ⟨profile, ?_⟩
  intro π r ok t seed random vk msg ctx out raw trial s m op sk pk rep nonceSeed e
  exact ⟨same_key profile t s seed,
    trial_eq profile t s m seed (frame ctx msg) nonceSeed trial,
    verdict profile t op (key profile t s) (signer profile t s m) vk msg ctx raw,
    accepted profile t s (MlSampling.sampler_bounds profile s (streams π r profile ok))
      m seed random msg ctx out raw⟩

theorem composed44 : Composed RustMl.MlDsa44 := composed (Or.inl rfl)
theorem composed65 : Composed RustMl.MlDsa65 := composed (Or.inr rfl)

end Dsa.Native.MlStreams
