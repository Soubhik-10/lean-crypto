import Ecdsa.CombTable
import Ecdsa.Rust
import Ecdsa.Witness
import Ecdsa.Verdict

namespace Ecdsa
open Tables Rust

set_option exponentiation.threshold 521
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem source_schedule : publicOrder ∧ alternate := by decide

namespace P384
open Rust.P384 Witness.P384

def combTable : Seven := ⟨entry1, entry2, entry3, entry4, entry5, entry6, entry7⟩

theorem certificate :
    checked FIELD_PRIME ((bits+2)/3) (GENERATOR_X, GENERATOR_Y) combTable col1 col2 slopes := by
  decide

variable {G : Type} {A : Group G} (F : Affine A FIELD_PRIME)
    (g : G) (hg : A.coord g = some (GENERATOR_X, GENERATOR_Y))

theorem reads (k i : Nat) (hi : i < (bits+2)/3) :
    let rows := (bits+2)/3
    limbBit k i ||| (limbBit k (i+rows) <<< 1) ||| (limbBit k (i+2*rows) <<< 2) =
      digit k rows i := comb_digit k limbs _ i (by decide) hi

theorem fixed_base (k : Nat) (hk : k < 2^bits) :
    combRows (comb F combTable g _ (entries F hg certificate)) k ((bits+2)/3) 0 = A.mul g k :=
  mul_generator bits k hk _

include hg in
theorem verify_digest (P : Projective A FIELD_PRIME) (q : G) (e r s : Nat)
    (hr : valid SCALAR_ORDER r) (hs : valid SCALAR_ORDER s) (inverse : Nat → Nat)
    (hi : ∀ t, valid SCALAR_ORDER t → t * inverse t % SCALAR_ORDER = 1) :
    Tables.verify P publicOrder alternate SCALAR_ORDER ((2^64)^limbs) bits (F.read combTable.a) q e r s inverse ↔
      affineVerdict A SCALAR_ORDER g q e r s := by
  have gen : F.read combTable.a = g := F.recover _ _ hg
  rw [gen, source_schedule.1, source_schedule.2]
  exact verify_iff P (by decide) (by decide) (by decide) (by decide) g q e r s hr hs inverse hi

end P384

namespace P521
open Rust.P521 Witness.P521

def combTable : Seven := ⟨entry1, entry2, entry3, entry4, entry5, entry6, entry7⟩

theorem certificate :
    checked FIELD_PRIME ((bits+2)/3) (GENERATOR_X, GENERATOR_Y) combTable col1 col2 slopes := by
  decide

variable {G : Type} {A : Group G} (F : Affine A FIELD_PRIME)
    (g : G) (hg : A.coord g = some (GENERATOR_X, GENERATOR_Y))

theorem reads (k i : Nat) (hi : i < (bits+2)/3) :
    let rows := (bits+2)/3
    limbBit k i ||| (limbBit k (i+rows) <<< 1) ||| (limbBit k (i+2*rows) <<< 2) =
      digit k rows i := comb_digit k limbs _ i (by decide) hi

theorem fixed_base (k : Nat) (hk : k < 2^bits) :
    combRows (comb F combTable g _ (entries F hg certificate)) k ((bits+2)/3) 0 = A.mul g k :=
  mul_generator bits k hk _

include hg in
theorem verify_digest (P : Projective A FIELD_PRIME) (q : G) (e r s : Nat)
    (hr : valid SCALAR_ORDER r) (hs : valid SCALAR_ORDER s) (inverse : Nat → Nat)
    (hi : ∀ t, valid SCALAR_ORDER t → t * inverse t % SCALAR_ORDER = 1) :
    Tables.verify P publicOrder alternate SCALAR_ORDER ((2^64)^limbs) bits (F.read combTable.a) q e r s inverse ↔
      affineVerdict A SCALAR_ORDER g q e r s := by
  have gen : F.read combTable.a = g := F.recover _ _ hg
  rw [gen, source_schedule.1, source_schedule.2]
  exact verify_iff P (by decide) (by decide) (by decide) (by decide) g q e r s hr hs inverse hi

end P521

end Ecdsa
