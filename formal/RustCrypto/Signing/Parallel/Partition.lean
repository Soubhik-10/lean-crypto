module
public import RustCrypto.Signing.Parallel.Counter
public import RustCrypto.Signing.Parallel.Window
public import RustCrypto.Signing.Parallel.Schedule
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelPartition
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev Interval := Nat × Nat

/-- Ordered half-open intervals cover the complete requested range without gaps. -/
def Contiguous : Nat → Nat → List Interval → Prop
  | first, last, [] => first = last
  | first, last, interval :: rest =>
      interval.1 = first ∧ first ≤ interval.2 ∧ Contiguous interval.2 last rest

theorem contiguous_le (first last : Nat) (intervals : List Interval)
    (covers : Contiguous first last intervals) : first ≤ last := by
  induction intervals generalizing first with
  | nil => exact Nat.le_of_eq covers
  | cons interval rest ih => exact Nat.le_trans covers.2.1 (ih interval.2 covers.2.2)

theorem contiguous_member_bounds (first last : Nat) (intervals : List Interval)
    (covers : Contiguous first last intervals) (interval : Interval) (member : interval ∈ intervals) :
    first ≤ interval.1 ∧ interval.1 ≤ interval.2 ∧ interval.2 ≤ last := by
  induction intervals generalizing first with
  | nil => simp only [List.not_mem_nil] at member
  | cons head rest ih =>
      rcases List.mem_cons.mp member with same | later
      · subst interval
        exact ⟨Nat.le_of_eq covers.1.symm,by simpa only [covers.1] using covers.2.1,
          contiguous_le head.2 last rest covers.2.2⟩
      · have tailBounds := ih head.2 covers.2.2 later
        exact ⟨Nat.le_trans covers.2.1 tailBounds.1,tailBounds.2⟩

theorem contiguous_append (first middle last : Nat) (left right : List Interval)
    (hleft : Contiguous first middle left) (hright : Contiguous middle last right) :
    Contiguous first last (left ++ right) := by
  induction left generalizing first with
  | nil =>
      change first = middle at hleft
      subst middle
      exact hright
  | cons interval rest ih =>
      exact ⟨hleft.1,hleft.2.1,ih interval.2 hleft.2.2⟩

def searchIntervals (header : List U8) (message : RustCrypto.CounterSearch.Node) :
    List Interval → Option (Nat × RustCrypto.CounterSearch.Digits)
  | [] => none
  | interval :: rest =>
      (ParallelCounter.search header message interval.1 (interval.2-interval.1)).orElse
        (fun _ => searchIntervals header message rest)

theorem contiguous_search (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (first last : Nat) (intervals : List Interval) (covers : Contiguous first last intervals) :
    searchIntervals header message intervals = ParallelCounter.search header message first (last-first) := by
  induction intervals generalizing first with
  | nil => simp only [Contiguous] at covers; simp only [covers,Nat.sub_self,searchIntervals,ParallelCounter.search_zero]
  | cons interval rest ih =>
      rcases interval with ⟨left,right⟩
      rcases covers with ⟨rfl,hfirst,htail⟩
      have hlast := contiguous_le right last rest htail
      rw [searchIntervals,ih right htail]
      change (ParallelCounter.search header message left (right-left)).orElse
        (fun _ => ParallelCounter.search header message right (last-right)) =
          ParallelCounter.search header message left (last-left)
      have hstart : left+(right-left) = right := by omega
      have bridge := ParallelCounter.search_append header message left (right-left) (last-right)
      rw [hstart] at bridge
      rw [←bridge]
      congr 1
      omega

theorem searchIntervals_append (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (left right : List Interval) :
    searchIntervals header message (left ++ right) =
      (searchIntervals header message left).orElse (fun _ => searchIntervals header message right) := by
  induction left with
  | nil => rfl
  | cons interval rest ih =>
      simp only [List.cons_append,searchIntervals,ih]
      cases ParallelCounter.search header message interval.1 (interval.2-interval.1) <;> rfl

def searchGroups (header : List U8) (message : RustCrypto.CounterSearch.Node) :
    List (List Interval) → Option (Nat × RustCrypto.CounterSearch.Digits)
  | [] => none
  | window :: rest =>
      (searchIntervals header message window).orElse (fun _ => searchGroups header message rest)

theorem searchGroups_flatten (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (windows : List (List Interval)) :
    searchGroups header message windows = searchIntervals header message windows.flatten := by
  induction windows with
  | nil => rfl
  | cons window rest ih => rw [searchGroups,List.flatten_cons,searchIntervals_append,ih]

/-- Both the outer windows and their inner worker chunks preserve the least full ordinal. -/
theorem contiguous_groups_search (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (first last : Nat) (windows : List (List Interval))
    (covers : Contiguous first last windows.flatten) :
    searchGroups header message windows = ParallelCounter.search header message first (last-first) := by
  rw [searchGroups_flatten]
  exact contiguous_search header message first last windows.flatten covers

def foldIntervals {α : Type} (attempt : Interval → Option α) : List Interval → Option α
  | [] => none
  | interval :: rest => (attempt interval).orElse (fun _ => foldIntervals attempt rest)

def foldGroups {α : Type} (attempt : Interval → Option α) (windows : List (List Interval)) : Option α :=
  foldIntervals attempt windows.flatten

theorem foldIntervals_congr {α : Type} (left right : Interval → Option α) (intervals : List Interval)
    (agree : ∀ interval ∈ intervals, left interval = right interval) :
    foldIntervals left intervals = foldIntervals right intervals := by
  induction intervals with
  | nil => rfl
  | cons interval rest ih =>
      rw [foldIntervals,foldIntervals,agree interval (by simp)]
      rw [ih (fun i hi => agree i (by simp [hi]))]

theorem foldGroups_congr {α : Type} (left right : Interval → Option α) (windows : List (List Interval))
    (agree : ∀ interval ∈ windows.flatten, left interval = right interval) :
    foldGroups left windows = foldGroups right windows :=
  foldIntervals_congr left right windows.flatten agree

theorem foldIntervals_map {α β : Type} (attempt : Interval → Option α) (convert : α → β)
    (intervals : List Interval) :
    (foldIntervals attempt intervals).map convert =
      foldIntervals (fun interval => (attempt interval).map convert) intervals := by
  induction intervals with
  | nil => rfl
  | cons interval rest ih =>
      cases found : attempt interval with
      | none => simpa only [foldIntervals,found,Option.orElse_none,Option.map_none] using ih
      | some value => simp only [foldIntervals,found,Option.orElse_some,Option.map_some]

theorem foldGroups_map {α β : Type} (attempt : Interval → Option α) (convert : α → β)
    (windows : List (List Interval)) :
    (foldGroups attempt windows).map convert =
      foldGroups (fun interval => (attempt interval).map convert) windows :=
  foldIntervals_map attempt convert windows.flatten

theorem foldIntervals_search (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (intervals : List Interval) :
    foldIntervals (fun interval => ParallelCounter.search header message interval.1 (interval.2-interval.1)) intervals =
      searchIntervals header message intervals := by
  induction intervals with
  | nil => rfl
  | cons interval rest ih => simp only [foldIntervals,searchIntervals,ih]

theorem foldGroups_search (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (windows : List (List Interval)) :
    foldGroups (fun interval => ParallelCounter.search header message interval.1 (interval.2-interval.1)) windows =
      searchGroups header message windows := by
  rw [foldGroups,foldIntervals_search,searchGroups_flatten]

/-- Actual interval-worker results compose using their individual source contracts, including exhaustion. -/
theorem source_groups_search (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (first last : Nat) (windows : List (List Interval))
    (actual : Interval → Option (U64 × RustCrypto.CounterSearch.Digits))
    (covers : Contiguous first last windows.flatten)
    (sourceCalls : ∀ interval ∈ windows.flatten, ParallelCounter.ordinalResult (actual interval) =
      ParallelCounter.search header message interval.1 (interval.2-interval.1)) :
    ParallelCounter.ordinalResult (foldGroups actual windows) =
      ParallelCounter.search header message first (last-first) := by
  unfold ParallelCounter.ordinalResult
  rw [foldGroups_map]
  have agree : ∀ interval ∈ windows.flatten,
      (actual interval).map (fun entry => (entry.1.val,entry.2)) =
        ParallelCounter.search header message interval.1 (interval.2-interval.1) := sourceCalls
  rw [foldGroups_congr _ _ windows agree,foldGroups_search]
  exact contiguous_groups_search header message first last windows covers

def intervalsBy (point : Nat → Nat) (count : Nat) : List Interval :=
  (List.range count).map (fun i => (point i,point (i+1)))

theorem intervalsBy_cover (point : Nat → Nat) (count : Nat)
    (ordered : ∀ i < count, point i ≤ point (i+1)) :
    Contiguous (point 0) (point count) (intervalsBy point count) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      have hprevious := ih (fun i hi => ordered i (by omega))
      have hlast : Contiguous (point count) (point (count+1)) [(point count,point (count+1))] :=
        ⟨rfl,ordered count (by omega),rfl⟩
      simpa only [intervalsBy,List.range_succ,List.map_append,List.map_singleton] using
        contiguous_append (point 0) (point count) (point (count+1))
          (intervalsBy point count) [(point count,point (count+1))] hprevious hlast

def chunkIntervals (first last : Nat) : List Interval :=
  intervalsBy (fun i => min (first+i*64) last) ((last-first) ⌈/⌉ 64)

/-- These endpoints are the actual source chunk formula, including a short final chunk. -/
theorem chunk_endpoints (first last index : Nat)
    (within : index < (last-first) ⌈/⌉ 64) :
    min (first+index*64) last = first+index*64 ∧
      min (first+(index+1)*64) last = min (first+index*64+64) last := by
  rw [Nat.ceilDiv_eq_add_pred_div] at within
  constructor
  · apply Nat.min_eq_left
    omega
  · congr 1
    omega

theorem chunkIntervals_cover (first last : Nat) (bounds : first ≤ last) :
    Contiguous first last (chunkIntervals first last) := by
  have hcover := intervalsBy_cover (fun i => min (first+i*64) last) ((last-first) ⌈/⌉ 64)
    (by intro i hi; omega)
  have hfirst : min (first+0*64) last = first := by omega
  have hlast : min (first+((last-first) ⌈/⌉ 64)*64) last = last := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  simpa only [chunkIntervals,hfirst,hlast] using hcover

/-- The mathematical dispatch plan uses the exact endpoint proved for the source window helper. -/
def windowGroups (first last workers : Nat) : List (List Interval) :=
  if first < last then
    chunkIntervals first (ParallelWindow.windowEnd first last workers) ::
      windowGroups (ParallelWindow.windowEnd first last workers) last workers
  else []
termination_by last-first
decreasing_by
  have _progress := ParallelWindow.window_progress first last workers (by assumption)
  omega

theorem windowGroups_cover (first last workers : Nat) (bounds : first ≤ last) :
    Contiguous first last (windowGroups first last workers).flatten := by
  rw [windowGroups]
  by_cases active : first < last
  · rw [ite_eq_left active,List.flatten_cons]
    have progress := ParallelWindow.window_progress first last workers active
    exact contiguous_append first (ParallelWindow.windowEnd first last workers) last
      (chunkIntervals first (ParallelWindow.windowEnd first last workers))
      (windowGroups (ParallelWindow.windowEnd first last workers) last workers).flatten
      (chunkIntervals_cover _ _ (Nat.le_of_lt progress.1))
      (windowGroups_cover _ _ workers progress.2)
  · simp only [ite_eq_right active,List.flatten_nil,Contiguous]
    omega
termination_by last-first
decreasing_by
  have _progress := ParallelWindow.window_progress first last workers active
  omega

/-- Exact bounded windows, including the final short window, search every ordinal from zero to the limit. -/
theorem bounded_windows_search (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (limit workers : Nat) :
    searchGroups header message (windowGroups 0 limit workers) =
      ParallelCounter.search header message 0 limit := by
  simpa only [Nat.sub_zero] using contiguous_groups_search header message 0 limit
    (windowGroups 0 limit workers) (windowGroups_cover 0 limit workers (Nat.zero_le limit))

/-- An accepted result from a completed, contiguous prefix is already the full bounded result.
Later unclaimed chunks cannot precede that result. Ordered worker selection and completion
remain the explicit executor boundary. -/
theorem source_prefix_success (header : List U8) (message : RustCrypto.CounterSearch.Node)
    (first middle last : Nat) (windows : List (List Interval))
    (actual : Interval → Option (U64 × RustCrypto.CounterSearch.Digits))
    (found : U64 × RustCrypto.CounterSearch.Digits)
    (covers : Contiguous first middle windows.flatten) (within : middle ≤ last)
    (sourceCalls : ∀ interval ∈ windows.flatten, ParallelCounter.ordinalResult (actual interval) =
      ParallelCounter.search header message interval.1 (interval.2-interval.1))
    (selected : foldGroups actual windows = some found) :
    ParallelCounter.ordinalResult (some found) =
      ParallelCounter.search header message first (last-first) := by
  have firstBound := contiguous_le first middle windows.flatten covers
  have searched := source_groups_search header message first middle windows actual covers sourceCalls
  rw [selected] at searched
  have length : middle-first+(last-middle) = last-first := by omega
  rw [←length,ParallelCounter.search_append,←searched]
  rfl
end RustCrypto.ParallelPartition
