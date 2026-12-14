import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.NatFragmentAcceptance
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate

open Fir.Wasm
open private firstDuplicateIndexed? from Fir.Wasm.Validate
open private noDuplicate from FirBlueprint.Targets.NatFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

theorem pair_keys (first : Bool) :
    firstDuplicateIndexed? ((symbolic first).imports.map (·.key)) = none := by
  apply noDuplicate
  conv =>
    pattern Array.toList _
    cbv
  simp [List.nodup_cons]

theorem pair_names (first : Bool) :
    firstDuplicateIndexed? ((symbolic first).imports.map fun i => (i.moduleName, i.itemName)) = none := by
  cbv

theorem pair_prefix (first : Bool) :
    validateImportPrefix (operations.mapIdx runtimeImport).toList
      (symbolic first).imports.toList 0 = .ok () := by
  cbv

theorem pair_operations :
    validateOperations operations.toList 0 = .ok () := by
  cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
