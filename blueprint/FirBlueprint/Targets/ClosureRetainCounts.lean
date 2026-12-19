import FirBlueprint.Targets.ClosureExactCount
import Fir.Wasm.Concrete.OwnershipFrameCorrectness

open Fir.LeanIR.Impure
open Fir.Wasm.Concrete (ClosureRetainCapacity)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Room required by `ClosureRetainCapacity`. That premise checks one free
increment even on persistent cells. Their count stays the same because
`incrementReference` skips the update. Ordinary references accumulate. -/
def retainDemand (values : List Value) (loc : Location) (persistent : Bool) : Nat :=
  if persistent then 1 else values.countP (retainsLocation loc)

/-- A bound charging every occurrence suffices for either kind of cell. -/
theorem retainDemand_le {values : List Value} {loc : Location}
    (member : Value.object (.heap loc) ∈ values) (persistent : Bool) :
    retainDemand values loc persistent ≤ values.countP (retainsLocation loc) := by
  unfold retainDemand
  split
  · exact Nat.pos_of_ne_zero fun zero => retainCount_eq_zero.mp zero member
  · exact Nat.le_refl _

/-- Look up each referenced address before any retain has run.
Check the count if the first matching cell is live. -/
def RetainCounts (rt : RuntimeState) (values : List Value) : Prop :=
  ∀ loc cell, Value.object (.heap loc) ∈ values →
    findCell? rt.heap loc = some cell → cell.live = true →
    cell.rc + retainDemand values loc cell.persistent < UInt32.size

/-- The initial counts suffice at every successful prefix. No liveness
of the rest of the row is required. -/
theorem closureRetainCapacity_of_counts {rt : RuntimeState} {values : List Value}
    (bound : RetainCounts rt values) : ClosureRetainCapacity rt values := by
  intro prior location suffix before cell' valuesEq folded foundBefore liveBefore
  rw [(retainFold_effect folded).2 location] at foundBefore
  cases foundStart : findCell? rt.heap location with
  | none => rw [foundStart] at foundBefore; contradiction
  | some cell =>
    rw [foundStart, Option.map_some] at foundBefore
    cases Option.some.inj foundBefore
    have liveStart : cell.live = true := by
      split at liveBefore <;> exact liveBefore
    have member : Value.object (.heap location) ∈ values := by simp [valuesEq]
    have room := bound location cell member foundStart liveStart
    cases frozen : cell.persistent
    · simp [retainDemand, frozen, valuesEq, List.countP_append,
        retainsLocation] at room
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simpa [retainDemand, frozen] using room

/-- When the whole row can be retained, the last occurrence of each
address witnesses the static bound. Without success a bad reference
can make a later occurrence unreachable. -/
theorem closureRetainCapacity_iff_counts {rt after : RuntimeState} {values : List Value}
    (done : values.foldlM retainOwnedValue rt = .ok after) :
    ClosureRetainCapacity rt values ↔ RetainCounts rt values := by
  refine ⟨?_, closureRetainCapacity_of_counts⟩
  intro capacity loc cell member found live
  obtain ⟨tail, head, split, last⟩ :=
    List.eq_append_cons_of_mem (List.mem_reverse.mpr member)
  have row : values = head.reverse ++ .object (.heap loc) :: tail.reverse := by
    simpa using congrArg List.reverse split
  rw [row, List.foldlM_append] at done
  cases folded : head.reverse.foldlM retainOwnedValue rt with
  | error => rw [folded] at done; cases done
  | ok before =>
    have seen := (retainFold_effect folded).2 loc
    rw [found, Option.map_some] at seen
    have check := capacity _ _ _ _ _ row folded seen (by split <;> exact live)
    have none : tail.reverse.countP (retainsLocation loc) = 0 :=
      retainCount_eq_zero.mpr (by simpa using last)
    cases frozen : cell.persistent <;>
      simpa [retainDemand, frozen, row, List.countP_append, List.countP_cons,
        none, retainsLocation, Nat.add_assoc] using check

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
