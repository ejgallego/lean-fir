import FirBlueprint.Targets.ClosureTakeFrame

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A nonpersistent capture gains one reference per occurrence only if
another owner keeps the parent. Persistent captures never change. -/
def cellAfterTake (owners : Nat) (captures : Array Value) (loc : Location)
    (cell : HeapCell) : HeapCell :=
  if owners = 1 ∨ cell.persistent = true then cell
  else { cell with
      rc := cell.rc + captures.toList.countP (retainsLocation loc) }

/-- Exact parent and child lookups after consuming one reference.
The parent is absent from its own captures, as for a fresh PAP whose
captures were already live at allocation. -/
theorem rcCall_cells
    {before after : RuntimeState} {location : Location} {parent : HeapCell}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (found : findCell? before.heap location = some parent)
    (ordinary : parent.persistent = false)
    (taken : takeClosureApplication before location = .ok (after, fn, arity, captures))
    (absent : Value.object (.heap location) ∉ captures.toList) :
    findCell? after.heap location =
      some { parent with rc := parent.rc - 1, live := decide (1 < parent.rc) } ∧
    ∀ loc cell, loc ≠ location → findCell? before.heap loc = some cell →
      findCell? after.heap loc = some (cellAfterTake parent.rc captures loc cell) := by
  obtain ⟨_, actual, hit, live, pos, cells⟩ := closureTake_effect taken
  cases Option.some.inj (hit.symm.trans found)
  refine ⟨?_, ?_⟩
  · have effect := cells location
    have zero : captures.toList.countP (retainsLocation location) = 0 := by
      apply List.countP_eq_zero.mpr
      intro v mem eq
      cases v with
      | object ref =>
        cases ref with
        | tagged => cases eq
        | heap l =>
          cases (show l = location from beq_iff_eq.mp eq)
          exact absent mem
      | _ => cases eq
    have owned := pos ordinary
    by_cases only : parent.rc = 1
    · simpa [found, ordinary, only] using effect
    · have many : 1 < parent.rc := by omega
      simpa [found, ordinary, only, many, zero, live] using effect
  · intro l c other start
    by_cases only : parent.rc = 1 <;>
      simpa [cellAfterTake, start, ordinary, only, other] using cells l

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
