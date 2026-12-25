module
public import LeanSphincs.RecoverLayer

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.climb
set_option maxHeartbeats 900000

private theorem position_div (c i z : Nat) (hz : z ≤ 10) :
    (c * 1024 + i) / 2^z = c * 2^(10-z) + i / 2^z := by
  have h : c * 1024 = 2^z * (c * 2^(10-z)) := by
    rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_of_le hz]
  rw [h, Nat.mul_add_div (by positivity)]

private theorem fold_eq {α β : Type} (xs : List α) (x : β) (f g : β → α → β)
    (h : ∀ a ∈ xs, ∀ y, f y a = g y a) : xs.foldl f x = xs.foldl g x := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h a (by simp)]
    apply ih
    exact fun b hb => h b (by simp [hb])

/-- FORS uses an absolute leaf number in Rust. At height z the reference
    offsets the local index by the remaining width of each preceding tree. -/
private theorem fors_climb (p : Bytes) (t k c i : Nat) (node : Bytes) (path : List Bytes)
    (h : path.length = 10) :
    run (Spec.climb (fun z j => Spec.th p (Spec.adrs 0 t Spec.FORS_TREE k z j))
      node (c*1024+i) path) =
    run (Spec.climb (Spec.forsNode p t k c) node i path) := by
  rw [Spec.climb,Spec.climb,run_foldlM,run_foldlM]
  apply fold_eq
  rintro ⟨b,z⟩ hb v
  have hz : z < 10 := (List.mem_zipIdx' hb).1.trans_eq h
  have parity : (c*1024+i) / 2^z % 2 = i / 2^z % 2 := by
    rw [position_div _ _ _ hz.le, show 10-z = (9-z)+1 by omega, Nat.pow_succ,
      ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_mod_self_right]
  simp only [position_div c i (z+1) hz,parity,Spec.forsNode,show Spec.A = 10 from rfl]

/-- With the absolute position returned by the Rust digest decoder, the ten
    FORS siblings yield the reference tree root and leave the next opening intact. -/
theorem climb_fors (a : hash.HashContext) (s : Slice U8) (pos : U32) (node : Block 20#usize)
    (p : Bytes) (t k c i : Nat) (hp : pos.val = c*1024+i)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 0 ++ Spec.be 8 t ++
      Spec.be 1 Spec.FORS_TREE ++ Spec.be 4 k)
    (xs : List Bytes) (rest : Bytes) (hx : Fixed 20 xs) (hlen : xs.length = 10)
    (hs : native s.val = xs.flatten ++ rest) :
    tree.climb a s pos params.FORS_HEIGHT node ⦃ out =>
      out.1.map (fun n => native n.val) =
        some (run (Spec.climb (Spec.forsNode p t k c) (native node.val) i xs)) ∧
      out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.val = rest ⦄ := by
  simp only [List.append_assoc] at ha
  apply WP.spec_mono (climb_path_bytes a s pos params.FORS_HEIGHT node p _ ha xs rest hx
    (by simpa [params.FORS_HEIGHT] using hlen) hs)
  intro out ho
  refine ⟨?_,ho.2⟩
  rw [← fors_climb _ _ _ _ _ _ _ hlen]
  simpa only [hp,Spec.adrs,List.append_assoc] using ho.1

end V160.Source
