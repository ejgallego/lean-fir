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

/-- The same initial budget suffices for the first take. Restrict
membership to the fixed row, drop the later occurrences and use
monotonicity of live counts under the first transfer. -/
theorem EnlargedRoom.first
    {rt : RuntimeState} {owners : Nat} {fixed supplied : Array Value}
    (room : EnlargedRoom rt owners fixed supplied)
    (earlier : ∀ l, Value.object (.heap l) ∈ fixed.toList → l < rt.nextLocation) :
    (∀ l, Value.object (.heap l) ∈ fixed.toList →
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true) ∧
    RetainCounts rt fixed.toList := by
  have each (l) (m : Value.object (.heap l) ∈ fixed.toList) :=
    room.2 l (earlier _ m) (by rw [Array.toList_append]; exact List.mem_append_left _ m)
  constructor
  · intro l m
    obtain ⟨c, found, live, _⟩ := each l m
    exact ⟨c, found, live⟩
  · intro l c m found _
    obtain ⟨other, lookup, _, bound⟩ := each l m
    cases Option.some.inj (lookup.symm.trans found)
    apply Nat.lt_of_le_of_lt _ bound
    apply Nat.add_le_add
    · unfold cellAfterTake
      split <;> simp
    · simp [retainDemand, Array.toList_append, List.countP_append]
      split <;> omega

/-- The input budget characterizes the liveness and count premises of
the next dispatch. The first row predates both closures. The supplied
arguments can also mention the first parent. -/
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
    EnlargedRoom rt owners fixed supplied ↔
      (∀ l, Value.object (.heap l) ∈ (fixed ++ supplied).toList →
        ∃ c, findCell? final.heap l = some c ∧ c.live = true) ∧
      CaptureRoom final (rt.nextLocation + 1) (fixed ++ supplied) := by
  let row := (fixed ++ supplied).toList
  let ready := fun l => ∃ c, findCell? final.heap l = some c ∧ c.live = true ∧
    c.rc + retainDemand row l c.persistent < UInt32.size
  have before (l) (mem : Value.object (.heap l) ∈ row) : l ≤ rt.nextLocation := by
    rw [show row = fixed.toList ++ supplied.toList from Array.toList_append, List.mem_append] at mem
    exact mem.elim (fun m => Nat.le_of_lt (earlier l m)) (targets l)
  have absent : Value.object (.heap rt.nextLocation) ∉ fixed.toList :=
    fun h => (Nat.lt_irrefl _) (earlier _ h)
  have here : Value.object (.heap rt.nextLocation) ∈ row ↔
      Value.object (.heap rt.nextLocation) ∈ supplied.toList := by
    simp [row, absent]
  have first : ready rt.nextLocation ↔
      1 < owners ∧ owners - 1 + supplied.toList.countP (retainsLocation rt.nextLocation) <
        UInt32.size := by
    have count : row.countP (retainsLocation rt.nextLocation) =
        supplied.toList.countP (retainsLocation rt.nextLocation) := by
      unfold row
      rw [Array.toList_append, List.countP_append, retainCount_eq_zero.mpr absent, Nat.zero_add]
    simp [ready, parent, semanticClosureCell, retainDemand, count]
  have prior (l) (lt : l < rt.nextLocation) : ready l ↔
      ∃ c, findCell? rt.heap l = some c ∧ c.live = true ∧
        (cellAfterTake owners fixed l c).rc + retainDemand row l c.persistent < UInt32.size := by
    unfold ready
    rw [older l lt]
    cases findCell? rt.heap l with
    | none => simp
    | some c =>
      by_cases h : owners = 1 ∨ c.persistent = true <;> simp [cellAfterTake, h]
  have bound : EnlargedRoom rt owners fixed supplied ↔
      ∀ l, Value.object (.heap l) ∈ row → ready l := by
    constructor
    · rintro ⟨parentBound, ordinary⟩ l mem
      rcases Nat.lt_or_eq_of_le (before l mem) with lt | rfl
      · exact (prior l lt).mpr (ordinary l lt mem)
      · exact first.mpr (parentBound (here.mp mem))
    · intro all
      exact ⟨fun m => first.mp (all _ (here.mpr m)), fun l lt m => (prior l lt).mp (all l m)⟩
  rw [bound]
  constructor
  · intro all
    refine ⟨fun l m => ?_, ?_⟩
    · obtain ⟨c, h, live, _⟩ := all l m
      exact ⟨c, h, live⟩
    · intro l c mem found _
      obtain ⟨d, h, _, count⟩ := all l mem
      cases Option.some.inj (h.symm.trans found)
      rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le (before l mem)))]
      exact count
  · rintro ⟨refs, room⟩ l mem
    obtain ⟨c, found, live⟩ := refs l mem
    have count := room l c mem found live
    rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le (before l mem)))] at count
    exact ⟨c, found, live, count⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
