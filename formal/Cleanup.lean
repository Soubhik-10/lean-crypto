import Std

namespace Cleanup

/-- MIR local numbers are scoped to one function. The stack contains only
owned slots. An explicit wipe retires a manual buffer in place. A destructor
must additionally respect reverse scope order. Transfers leave a live owner
outside the frame, whereas relocation preserves the local obligation. -/
inductive Event where
  | own (n : Nat)
  | relocate (src dst : Nat)
  | transfer (n : Nat)
  | publish (n : Nat)
  | access (n : Nat)
  | wipe (n : Nat)
  | pop (n : Nat)
  | retire (n : Nat)
  | finish
  deriving DecidableEq

abbrev Stack := List Nat
abbrev State := Stack × Option Nat

def tick (s : State) : Event → Option State
  | .own n =>
    if s.2.isNone && !s.1.contains n then some (n :: s.1, none) else none
  | .relocate n m =>
    if s.2.isNone && s.1.contains n && !s.1.contains m then some (s.1.replace n m, none) else none
  | .transfer n | .publish n =>
    if s.2.isNone && s.1.contains n then some (s.1.erase n, none) else none
  | .access n =>
    if s.2.isNone && s.1.contains n then some s else none
  | .wipe n =>
    if s.2.isNone && s.1.contains n then some (s.1, some n) else none
  | .pop n =>
    if s.2 == some n && s.1.head? == some n then some (s.1.drop 1, none) else none
  | .retire n =>
    if s.2 == some n then some (s.1.erase n, none) else none
  | .finish =>
    if s.2.isNone && s.1.isEmpty then some ([], none) else none

/-- A successful release must consume the matching, immediately preceding
wipe. There is no persistent permission that could survive reuse on a retry. -/
theorem release_after_wipe {s t u : State} {a : Event} {n : Nat}
    (ha : tick s a = some t)
    (hb : tick t (.pop n) = some u ∨ tick t (.retire n) = some u) :
    a = .wipe n ∧ n ∈ s.1 ∧ u.2 = none := by
  have h : t.2 = some n ∧ u.2 = none := by
    rcases hb with h | h <;> simp [tick] at h <;> grind
  cases a <;> simp [tick] at ha <;> grind

theorem return_empty {s t : State} (h : tick s .finish = some t) :
    s = ([], none) := by
  simp [tick] at h
  grind

/-- Relocating a guard preserves its position in the stack. The source must
be live and the destination must not already carry an obligation. -/
theorem move_owner {s t : State} {n m : Nat} (h : tick s (.relocate n m) = some t) :
    n ∈ s.1 ∧ m ∉ s.1 ∧ t = (s.1.replace n m, none) := by
  simp [tick] at h
  grind

theorem live_access {s t : State} {n : Nat} (h : tick s (.access n) = some t) :
    n ∈ s.1 := by
  simp [tick] at h
  grind

structure Edge where
  before : Stack
  events : List Event
  after : Stack

inductive Role where
  | borrowed | cache | signature | secret | scratch | pendingSignature
  deriving DecidableEq

abbrev Layout := List (Nat × Role)

def owned (layout : Layout) (n : Nat) : Bool :=
  match layout.lookup n with
  | some .secret | some .scratch | some .pendingSignature => true
  | _ => false

def allowed (layout : Layout) : Event → Bool
  | .finish => true
  | .transfer n => layout.lookup n == some .secret
  | .publish n => layout.lookup n == some .pendingSignature
  | .relocate n m => owned layout n && layout.lookup n == layout.lookup m
  | .own n | .access n | .wipe n | .retire n | .pop n => owned layout n

theorem caller_storage {layout : Layout} {n : Nat}
    (h : layout.lookup n = some .borrowed ∨ layout.lookup n = some .cache ∨
      layout.lookup n = some .signature) :
    allowed layout (.own n) = false ∧ allowed layout (.wipe n) = false ∧
    allowed layout (.transfer n) = false ∧ allowed layout (.publish n) = false := by
  rcases h with h | h | h <;> simp [allowed, owned, h]

/-- The signature under construction is locally owned. Only the copy into
the successful result ends its obligation without a wipe. -/
inductive ExitKind where
  | normal | counter | randomizer | success
  deriving DecidableEq

abbrev Lifetime := Nat × List (ExitKind × List Event)

def cleared (n : Nat) : List Event := [.own n, .wipe n, .retire n, .finish]

structure Frame where
  layout : Layout
  edges : List Edge

def checked (f : Frame) : Bool :=
  f.edges.all fun e => (e.events.all (allowed f.layout)) &&
    e.events.foldlM tick (e.before, none) == some (e.after, none)

/-- Forgetting the program counter overapproximates control flow. Every
finite concatenation with matching ownership annotations must be valid. -/
inductive Path (edges : List Edge) : Stack → List Event → Stack → Prop
  | nil (s) : Path edges s [] s
  | cons {e : Edge} {xs t} (mem : e ∈ edges) (rest : Path edges e.after xs t) :
      Path edges e.before (e.events ++ xs) t

def Sound (f : Frame) : Prop :=
  ∀ {s xs t}, Path f.edges s xs t →
    xs.all (allowed f.layout) = true ∧ xs.foldlM tick (s, none) = some (t, none)

theorem of_checked {f : Frame} (h : checked f = true) : Sound f := by
  intro s xs t path
  induction path with
  | nil => exact ⟨rfl, rfl⟩
  | @cons e xs t mem _ ih =>
    obtain ⟨roles, ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h e mem)
    rw [List.all_append, roles, ih.1, List.foldlM_append, eq_of_beq ok]
    exact ⟨rfl, ih.2⟩

/-- A second owned state produced by cloning cannot discharge the original
state's obligation, even when all copied bytes coincide. -/
theorem clone_drops_separately (n m : Nat) (h : n ≠ m) :
    [.own m, .wipe m, .pop m].foldlM tick ([n], none) = some ([n], none) := by
  simp [List.foldlM, tick, Ne.symm h]

/-- At a potentially unwinding call, the destination is still uninitialized.
The cleanup path ends at resume, or immediately propagates the exception. -/
structure Unwind where
  live : Stack
  drops : Stack
  pending : Option Nat
  draw : Option Nat

def checkUnwind (e : Unwind) : Bool :=
  e.live == e.drops &&
  e.pending.toList.all (fun n => !e.live.contains n) &&
  e.draw.toList.all (fun n => e.live.contains n)

def cleanupEvents (drops : Stack) : List Event :=
  drops.flatMap (fun n => [.wipe n, .pop n]) ++ [.finish]

def Resumes (e : Unwind) : Prop :=
  e.drops = e.live ∧
  (∀ n, e.pending = some n → n ∉ e.drops) ∧
  (∀ n, e.draw = some n → n ∈ e.drops) ∧
  (cleanupEvents e.drops).foldlM tick (e.live, none) = some ([], none)

theorem unwind_checked {e : Unwind} (h : checkUnwind e = true) : Resumes e := by
  simp only [checkUnwind, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨eq, pending⟩, draw⟩ := h
  refine ⟨eq.symm, ?_, ?_, ?_⟩
  · intro n hn
    have := pending n (by simp [hn])
    simpa [← eq] using this
  · intro n hn
    have := draw n (by simp [hn])
    simpa [← eq] using this
  · rw [← eq]
    generalize e.live = stack
    induction stack with
    | nil => rfl
    | cons n ns ih =>
      simp only [cleanupEvents, List.flatMap_cons, List.cons_append, List.nil_append] at ih ⊢
      simpa [List.foldlM, tick] using ih

end Cleanup
