import Fir.LeanIR.Runtime

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Incrementing a live, non-persistent heap cell by `amount` succeeds,
increases only that cell's reference count by `amount`, preserves
`nextLocation`, and leaves every other heap location unchanged. -/
theorem rcInc_cell
    {rt : RuntimeState} {l : Location} {c : HeapCell}
    (found : findCell? rt.heap l = some c)
    (live : c.live = true)
    (ordinary : c.persistent = false)
    (amount : Nat) :
    ∃ after,
      incValue rt (.object (.heap l)) amount true = .ok after ∧
      findCell? after.heap l = some { c with rc := c.rc + amount } ∧
      after.nextLocation = rt.nextLocation ∧
      ∀ x, x ≠ l → findCell? after.heap x = findCell? rt.heap x := by
  obtain ⟨after, setOk, atTarget, frame, _, nextLoc, _, _, _⟩ :=
    setCell_spec_of_find rt l c { c with rc := c.rc + amount } found
  refine ⟨after, ?_, atTarget, nextLoc, frame⟩
  simpa [incValue, incLocation, getLiveCell, found, live, ordinary,
    Bind.bind, Except.bind] using setOk

/-- Exact `fits` premise of `effectStepSimulates_inc_with_capacity` for a known
heap cell lookup with `c.rc + amount < UInt32.size`. -/
theorem rcInc_fits
    {rt : RuntimeState} {l : Location} {c : HeapCell} {amount : Nat}
    (found : findCell? rt.heap l = some c)
    (fits : c.rc + amount < UInt32.size) :
    ∀ (location : Location) (cell : HeapCell),
      Value.object (.heap l) = Value.object (.heap location) →
      findCell? rt.heap location = some cell →
      cell.rc + amount < UInt32.size := by
  intro location cell eq lookup
  cases eq
  rw [found] at lookup
  cases lookup
  exact fits

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
