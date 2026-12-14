import FirBlueprint.Targets.PairProgram
import FirTalos.Adapter

open Lean Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

private theorem sameBoolRec (b : Bool) : Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

private theorem projectPrinted : (`project : Name).toString = "project" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem mainPrinted : (`main : Name).toString = "main" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

theorem pair_adapted (first : Bool) (valid : validateModule (symbolic first) = .ok ()) :
    ∃ t, FirTalos.adapt (symbolic first) = .ok t := by
  cases first
  all_goals
    simp only [FirTalos.adapt, valid, pure, Except.pure, Bind.bind, Except.bind]
    conv =>
      pattern List.mapM ..
      cbv
    simp only [symbolic, List.toList_toArray, List.filterMap_cons, List.filterMap_nil]
    simp only [projectPrinted, mainPrinted]
    conv =>
      pattern Wasm.Module.validate _
      cbv
    exact ⟨_, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
