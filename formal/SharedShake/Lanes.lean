module
public import SharedShake.Contracts
public import SharedShake.LaneRust

@[expose] public section
namespace SharedShake.Lanes
open EthLib.Cryptography.Hash
open Batching.Constants (rustRotate rustRotate_eq)
namespace Model
open Batching.KeccakModel

/-- Componentwise word operations preserve the message index through the
    unrolled expression. The source recognizer checks the zero-shift guard. -/
def step {w : Nat} (s : State w) (ir : Fin 24) : State w :=
  LaneRust.round rustRotate LaneRust.offset LaneRust.constants[ir] s

def offset (i : Fin 25) : Fin 64 :=
  let src : Fin 25 := ⟨source[i] % 25, Nat.mod_lt _ (by decide)⟩
  ⟨Keccak.RHO[src].toNat % 64, Nat.mod_lt _ (by decide)⟩

def run {w : Nat} (s : State w) (order : List (Fin 24)) : State w :=
  order.foldl step s

end Model

open LeanCrypto.Shake
abbrev width := LaneRust.width
theorem widths : width false = 2 ∧ width true = 4 ∧
    (∀ avx2, width avx2 = laneWidth avx2) ∧
    (∀ avx2, LaneRust.wordWidth avx2 = width avx2) := by decide

theorem rotate_eq : rustRotate = fun v n => Keccak.rotl v (UInt64.ofNat n.val) :=
  funext fun v => funext (rustRotate_eq v)

theorem constants : ∀ ir : Fin 24, LaneRust.constants[ir] = Keccak.RC[ir] := by decide
theorem schedule : LaneRust.schedule = Batching.KeccakModel.indices := by decide
theorem rotations : ∀ i, LaneRust.offset i = Model.offset i := by decide

variable {w : Nat}

open Batching.KeccakModel in
set_option maxHeartbeats 3000000 in
theorem round_project (s : Batching.KeccakModel.State w) (ir : Fin 24) (j : Fin w) :
    project (Model.step s ir) j = Keccak.round ir (project s j) := by
  rw [Model.step, rotate_eq, constants, funext rotations, ← project_round]
  rfl

open Batching.KeccakModel in
theorem permutation (s : Batching.KeccakModel.State w) (j : Fin w) :
    project (Model.run s LaneRust.schedule) j = Keccak.keccakF (project s j) := by
  have commute (order : List (Fin 24)) (s : Batching.KeccakModel.State w) :
      project (Model.run s order) j =
        order.foldl (fun state ir => Keccak.round ir state) (project s j) := by
    induction order generalizing s with
    | nil => rfl
    | cons ir rest ih =>
      change project (Model.run (Model.step s ir) rest) j = _
      rw [ih, round_project]
      rfl
  rw [commute, schedule, scalar_rounds]

abbrev load := loadLE
def store (word : UInt64) (k : Fin 8) := (word >>> UInt64.ofNat (8 * k.val)).toUInt8

theorem little (bytes : Fin 8 → UInt8) (k : Fin 8) : store (load bytes) k = bytes k :=
  loadLE_byte bytes k

def permute (states : Fin w → State) (j : Fin w) : State :=
  unpack (Batching.KeccakModel.project (Model.run (pack states) LaneRust.schedule) j)

theorem project (states : Fin w → State) (j : Fin w) :
    permute states j = keccak (states j) := by
  rw [permute, permutation]
  rfl

def machine (w : Nat) : Machine w := ⟨load, store, permute⟩

theorem contract (w : Nat) : Contract (machine w) keccak := ⟨little, project⟩

end SharedShake.Lanes
