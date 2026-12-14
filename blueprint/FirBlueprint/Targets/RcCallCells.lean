import FirBlueprint.Targets.RcSharedParent
import FirBlueprint.Targets.RcExclusiveParent
import FirBlueprint.Targets.RcAliasReadiness

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A nonpersistent capture gains one reference per occurrence only if
another owner keeps the parent. Persistent captures never change. -/
def cellAfterTake (owners : Nat) (captures : Array Value) (loc : Location)
    (cell : HeapCell) : HeapCell :=
  if owners = 1 ∨ cell.persistent = true then cell
  else { cell with
      rc := cell.rc + captures.toList.countP (fun v => match v with
        | .object (.heap l) => l == loc
        | _ => false) }

/-- Exact parent and live child lookups after consuming one reference.
The parent is absent from its own captures, as for a fresh PAP whose
captures were already live at allocation. -/
theorem rcCall_cells
    {before after : RuntimeState} {location : Location} {parent : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? before.heap location = some parent)
    (live : parent.live = true) (ordinary : parent.persistent = false)
    (owned : 0 < parent.rc)
    (objectEq : parent.object = .closure fn arity captures)
    (taken : takeClosureApplication before location = .ok (after, fn, arity, captures))
    (absent : Value.object (.heap location) ∉ captures.toList) :
    findCell? after.heap location =
      some { parent with rc := parent.rc - 1, live := decide (1 < parent.rc) } ∧
    ∀ loc cell, loc ≠ location → findCell? before.heap loc = some cell → cell.live = true →
      findCell? after.heap loc = some (cellAfterTake parent.rc captures loc cell) := by
  by_cases only : parent.rc = 1
  · obtain ⟨dead, _, frame⟩ :=
      exclusiveParent_after_take found live ordinary only objectEq taken
    refine ⟨by simpa [only] using dead, ?_⟩
    intro loc cell other start _
    simpa [cellAfterTake, only] using (frame loc other).trans start
  · have shared : 1 < parent.rc := by omega
    obtain ⟨parentAfter, _, _⟩ :=
      sharedParent_after_take found live ordinary shared objectEq taken absent
    refine ⟨by simpa [shared, live] using parentAfter, ?_⟩
    intro loc cell other start alive
    have result :=
      sharedCaptured_after_take found live ordinary shared objectEq taken other start alive
    cases persistent : cell.persistent <;>
      simp [cellAfterTake, only, persistent] at result ⊢ <;> exact result


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
