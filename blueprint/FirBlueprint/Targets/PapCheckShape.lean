import FirBlueprint.Targets.PapCheckDecl
import FirBlueprint.Targets.PapCheckKeys
import FirBlueprint.Targets.PapCheckPrefix
import FirBlueprint.Targets.PairShapeCheck
import FirBlueprint.Targets.PapScanTables
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open private collected_shape from FirBlueprint.Targets.PairShapeCheck
open private pair_descriptorsUnique from FirBlueprint.Targets.PairModuleShape

/-- Deleting the caller branches leaves both exported declarations intact.
The reconstructed operation tables pass the symbolic shape check. -/
theorem pairModule_shape (q : Invocation) :
    validateModuleShape (pairModule q) = .ok () := by
  apply collected_shape _ (pairModule_functionNames_eq q) (pairModule_noDuplicate_importKeys q)
    (pairModule_import_names_unique q) (pairModule_validateImportPrefix_ok q)
    (pairModule_validateOperations_ok q) (pairModule_imports_filterMap_declaration?_eq_empty q)
    rfl rfl rfl _ _ rfl rfl rfl rfl rfl
  · rw [pairModule_closureDispatch]
    cbv
  · rw [pairModule_closureDescriptors]
    exact pair_descriptorsUnique

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
