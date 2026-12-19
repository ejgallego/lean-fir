import FirBlueprint.Targets.ClosureExactCount
import Fir.Wasm.Concrete.OwnershipFrameCorrectness

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Static alias-multiplicity bounds on live cells mentioned in the row suffice for
`ClosureRetainCapacity rt values`: each successful retain prefix increases a
location's reference count by at most the number of prior occurrences of that
location, leaving room for the current occurrence's increment. -/
theorem closureRetainCapacity_of_counts
    {rt : RuntimeState} {values : List Value}
    (bound : ∀ loc cell,
      Value.object (.heap loc) ∈ values →
      findCell? rt.heap loc = some cell →
      cell.live = true →
      cell.rc +
        values.countP (fun v => match v with | .object (.heap l) => l == loc | _ => false) <
          UInt32.size) :
    Fir.Wasm.Concrete.ClosureRetainCapacity rt values := by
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
    have staticBound := bound location cell member foundStart liveStart
    have countSplit :
        values.countP (fun v => match v with | .object (.heap l) => l == location | _ => false) =
          prior.countP (fun v => match v with | .object (.heap l) => l == location | _ => false) +
            (suffix.countP (fun v => match v with | .object (.heap l) => l == location | _ => false) + 1) := by
      rw [valuesEq, List.countP_append, List.countP_cons]
      simp
    split
    · omega
    · change cell.rc + prior.countP (fun v => match v with
        | .object (.heap l) => l == location | _ => false) + 1 < UInt32.size
      omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
