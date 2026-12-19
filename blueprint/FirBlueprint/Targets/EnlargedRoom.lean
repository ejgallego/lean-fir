import FirBlueprint.Targets.RcCallCells
import FirBlueprint.Targets.DispatchCapacity
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Budget the next dispatch before allocating either closure. An argument
can name the first parent. It then needs a surviving owner and room for
the new occurrences. Older cells must be live and have room after the
first take, including any retains it performs. -/
def EnlargedRoom (rt : RuntimeState) (owners : Nat) (fixed supplied : Array Value) : Prop :=
  (Value.object (.heap rt.nextLocation) ∈ supplied.toList →
    1 < owners ∧ owners - 1 + supplied.toList.countP (retainsLocation rt.nextLocation) <
      UInt32.size) ∧
  ∀ l, l < rt.nextLocation → Value.object (.heap l) ∈ (fixed ++ supplied).toList →
    ∃ c, findCell? rt.heap l = some c ∧ c.live = true ∧
      (cellAfterTake owners fixed l c).rc +
        retainDemand (fixed ++ supplied).toList l c.persistent < UInt32.size

/-- The static dispatch bound charges live references even on a transfer. A
supplied reference to an exclusively consumed parent costs nothing.
The row may contain missing keys or dead cells. -/
def EnlargedCounts (rt : RuntimeState) (owners : Nat) (fixed supplied : Array Value) : Prop :=
  (Value.object (.heap rt.nextLocation) ∈ supplied.toList → 1 < owners →
    owners - 1 + supplied.toList.countP (retainsLocation rt.nextLocation) < UInt32.size) ∧
  ∀ l c, l < rt.nextLocation → Value.object (.heap l) ∈ (fixed ++ supplied).toList →
    findCell? rt.heap l = some c → c.live = true →
    (cellAfterTake owners fixed l c).rc +
      retainDemand (fixed ++ supplied).toList l c.persistent < UInt32.size

/-- Survival of the combined row is independent of count capacity. -/
def EnlargedLive (rt : RuntimeState) (owners : Nat) (fixed supplied : Array Value) : Prop :=
  (Value.object (.heap rt.nextLocation) ∈ supplied.toList → 1 < owners) ∧
  ∀ l, l < rt.nextLocation → Value.object (.heap l) ∈ (fixed ++ supplied).toList →
    ∃ c, findCell? rt.heap l = some c ∧ c.live = true

/-- The joint test factors into independent liveness and capacity tests. -/
theorem enlargedRoom_split {rt : RuntimeState} {owners : Nat} {fixed supplied : Array Value} :
    EnlargedRoom rt owners fixed supplied ↔
      EnlargedLive rt owners fixed supplied ∧ EnlargedCounts rt owners fixed supplied := by
  constructor
  · intro room
    refine ⟨⟨fun m => (room.1 m).1, ?_⟩, fun m _ => (room.1 m).2, ?_⟩
    · intro l lt m
      obtain ⟨c, found, live, _⟩ := room.2 l lt m
      exact ⟨c, found, live⟩
    · intro l c lt m found _
      obtain ⟨other, hit, _, fit⟩ := room.2 l lt m
      cases Option.some.inj (hit.symm.trans found)
      exact fit
  · rintro ⟨refs, bound⟩
    refine ⟨fun h => ⟨refs.1 h, bound.1 h (refs.1 h)⟩, ?_⟩
    intro l lt m
    obtain ⟨c, hit, live⟩ := refs.2 l lt m
    exact ⟨c, hit, live, bound.2 _ c lt m hit live⟩

/-- The first take needs no more room than the combined row. -/
theorem EnlargedCounts.first
    {rt : RuntimeState} {owners : Nat} {fixed supplied : Array Value}
    (counts : EnlargedCounts rt owners fixed supplied)
    (earlier : ∀ l, Value.object (.heap l) ∈ fixed.toList → l < rt.nextLocation) :
    RetainCounts rt fixed.toList := by
  intro l c m found live
  apply Nat.lt_of_le_of_lt _ (counts.2 l c (earlier _ m)
    (by rw [Array.toList_append]; exact List.mem_append_left _ m) found live)
  apply Nat.add_le_add
  · unfold cellAfterTake
    split <;> simp
  · simp [retainDemand, Array.toList_append, List.countP_append]
    split <;> omega

/-- Restrict survival to the fixed captures. -/
theorem EnlargedLive.first
    {rt : RuntimeState} {owners : Nat} {fixed supplied : Array Value}
    (refs : EnlargedLive rt owners fixed supplied)
    (earlier : ∀ l, Value.object (.heap l) ∈ fixed.toList → l < rt.nextLocation) :
    ∀ l, Value.object (.heap l) ∈ fixed.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true :=
  fun l m => refs.2 l (earlier _ m)
    (by rw [Array.toList_append]; exact List.mem_append_left _ m)

/-- Both initial tests are exact on the heap containing the enlarged closure. -/
theorem enlargedRoom_iff
    {rt final : RuntimeState} {fn : Name} {arity owners : Nat}
    {fixed supplied : Array Value}
    (earlier : ∀ l, Value.object (.heap l) ∈ fixed.toList → l < rt.nextLocation)
    (targets : ∀ l, Value.object (.heap l) ∈ supplied.toList → l ≤ rt.nextLocation)
    (parent : findCell? final.heap rt.nextLocation =
      some { semanticClosureCell fn arity fixed with
        rc := owners - 1, live := decide (1 < owners) })
    (older : ∀ l, l < rt.nextLocation → findCell? final.heap l =
      (findCell? rt.heap l).map (cellAfterTake owners fixed l)) :
    (EnlargedCounts rt owners fixed supplied ↔
      CaptureRoom final (rt.nextLocation + 1) (fixed ++ supplied)) ∧
    (EnlargedLive rt owners fixed supplied ↔
      ∀ l, Value.object (.heap l) ∈ (fixed ++ supplied).toList →
        ∃ c, findCell? final.heap l = some c ∧ c.live = true) := by
  let row := (fixed ++ supplied).toList
  have before (l) (mem : Value.object (.heap l) ∈ row) : l ≤ rt.nextLocation := by
    rw [show row = fixed.toList ++ supplied.toList from Array.toList_append, List.mem_append] at mem
    exact mem.elim (fun m => Nat.le_of_lt (earlier l m)) (targets l)
  have absent : Value.object (.heap rt.nextLocation) ∉ fixed.toList :=
    fun h => (Nat.lt_irrefl _) (earlier _ h)
  have here : Value.object (.heap rt.nextLocation) ∈ row ↔
      Value.object (.heap rt.nextLocation) ∈ supplied.toList := by
    simp [row, absent]
  have count : row.countP (retainsLocation rt.nextLocation) =
      supplied.toList.countP (retainsLocation rt.nextLocation) := by
    unfold row
    rw [Array.toList_append, List.countP_append, retainCount_eq_zero.mpr absent, Nat.zero_add]
  let fits := fun l => ∀ c, findCell? final.heap l = some c → c.live = true →
    c.rc + retainDemand row l c.persistent < UInt32.size
  have first : fits rt.nextLocation ↔
      (1 < owners → owners - 1 + supplied.toList.countP (retainsLocation rt.nextLocation) <
        UInt32.size) := by
    simp [fits, parent, semanticClosureCell, retainDemand, count]
  have prior (l) (lt : l < rt.nextLocation) : fits l ↔
      ∀ c, findCell? rt.heap l = some c → c.live = true →
        (cellAfterTake owners fixed l c).rc + retainDemand row l c.persistent < UInt32.size := by
    unfold fits
    rw [older l lt]
    cases findCell? rt.heap l with
    | none => simp
    | some c =>
      by_cases h : owners = 1 ∨ c.persistent = true <;> simp [cellAfterTake, h]
  have exactCounts : EnlargedCounts rt owners fixed supplied ↔
      CaptureRoom final (rt.nextLocation + 1) (fixed ++ supplied) := by
    constructor
    · intro counts l c m hit live
      rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le (before l m)))]
      rcases Nat.lt_or_eq_of_le (before l m) with lt | rfl
      · exact (prior l lt).mpr (fun d => counts.2 l d lt m) c hit live
      · exact first.mpr (counts.1 (here.mp m)) c hit live
    · intro room
      have all (l) (m : Value.object (.heap l) ∈ row) : fits l := by
        intro c found live
        have h := room l c m found live
        rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le (before l m)))] at h
        exact h
      exact ⟨fun m => first.mp (all _ (here.mpr m)),
        fun l c lt m => (prior l lt).mp (all l m) c⟩
  refine ⟨exactCounts, ?_⟩
  have oldLive (l) (lt : l < rt.nextLocation) :
      (∃ c, findCell? final.heap l = some c ∧ c.live = true) ↔
        ∃ c, findCell? rt.heap l = some c ∧ c.live = true := by
    rw [older _ lt]
    cases findCell? rt.heap l with
    | none => simp
    | some c =>
      by_cases h : owners = 1 ∨ c.persistent = true <;> simp [cellAfterTake, h]
  constructor
  · intro refs l m
    rcases Nat.lt_or_eq_of_le (before l m) with lt | rfl
    · exact (oldLive _ lt).mpr (refs.2 l lt m)
    · simp [parent, refs.1 (here.mp m)]
  · intro live
    refine ⟨?_, fun l lt m => (oldLive _ lt).mp (live l m)⟩
    intro m
    simpa [parent] using live _ (here.mpr m)

/-- The dispatch proof uses a static count bound. Each shared take
also needs live references for the row it will actually retain. -/
def ReapplyRoom (rt : RuntimeState) (owners remaining : Nat) (fixed supplied : Array Value) : Prop :=
  EnlargedCounts rt owners fixed supplied ∧
    (1 < owners → ∀ l, Value.object (.heap l) ∈ fixed.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true) ∧
    (1 < remaining → EnlargedLive rt owners fixed supplied)

/-- For an already allocated fixed row, adding unconditional survival
to the two scan obligations recovers exactly the previous budget. -/
theorem enlargedRoom_iff_reapply_live
    {rt : RuntimeState} {owners remaining : Nat} {fixed supplied : Array Value}
    (earlier : ∀ l, Value.object (.heap l) ∈ fixed.toList → l < rt.nextLocation) :
    EnlargedRoom rt owners fixed supplied ↔
      ReapplyRoom rt owners remaining fixed supplied ∧ EnlargedLive rt owners fixed supplied := by
  rw [enlargedRoom_split]
  exact ⟨fun ⟨live, counts⟩ => ⟨⟨counts, fun _ => live.first earlier, fun _ => live⟩, live⟩,
    fun ⟨room, live⟩ => ⟨live, room.1⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
