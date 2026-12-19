import Lean.Elab.Tactic.Cbv

/-!
# Printed export names used by the projection examples

A symbolic name can print with escapes. Prove the spelling of each
fixed export used by the adapters under either rendering mode.
-/

open Lean
namespace FirBlueprint.Targets.ClosureExportNames

theorem sameBoolRec (b : Bool) :
    Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

theorem projectPrinted : (`project : Name).toString = "project" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

theorem mainPrinted : (`main : Name).toString = "main" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

end FirBlueprint.Targets.ClosureExportNames
