import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PairProgram
import FirTalos.Adapter

open Lean Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open FirBlueprint.Targets.ClosureExportNames (mainPrinted projectPrinted)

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
