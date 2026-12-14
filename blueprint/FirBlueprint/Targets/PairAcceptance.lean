import FirBlueprint.Targets.UnifiedFragmentAcceptance
import FirBlueprint.Targets.PairValidation
import FirBlueprint.Targets.PairProjectRow
import FirBlueprint.Targets.PairOperationOrder
import FirBlueprint.Targets.PairLowering
import FirBlueprint.Targets.PairImportShape
import FirBlueprint.Targets.PairModuleShape
import FirBlueprint.Targets.PairModuleValidation
import FirBlueprint.Targets.PairResolution
import FirBlueprint.Targets.PairAdaptation
import FirBlueprint.Targets.PairCallerLowering

open Fir.Wasm FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

/-- Production lowering emits the specified pair of functions and the ten
runtime operations in first-use order for the balanced schedule. -/
theorem projection_lowered (first : Bool) :
    lowerSupported (program first schedule) = .ok (symbolic first) :=
  pair_lowered first (pair_validated first schedule) (pair_cache first schedule)
    (pair_project_lowered_steps first schedule) (pair_entry_lowered_steps first schedule)
    (pair_collected first) pair_wellFormed

/-- The symbolic validator, adapter and concrete host resolver all accept
the generated module for each choice of return parameter. -/
theorem projection_accepted (first : Bool) :
    ∃ compiled, checkUnifiedCompilation (program first schedule) = .ok compiled ∧
      compiled.symbolic = symbolic first ∧ validateModule compiled.symbolic = .ok () ∧
      compiled.hosts.hosts.map (·.key) = operations.toList.map ImportKey.runtime ∧
      compiled.hosts.hosts.length = 10 := by
  have shape := pair_shape first (pair_collected first) (pair_keys first)
    (pair_names first) (pair_prefix first) pair_operations
  have valid := pair_valid first shape
  obtain ⟨adapted, adapt⟩ := pair_adapted first valid
  obtain ⟨hosts, resolved⟩ := pair_resolved first valid
  refine ⟨⟨symbolic first, adapted, hosts⟩, ?_, rfl, valid,
    pair_resolved_keys resolved, pair_resolved_length resolved⟩
  simp [checkUnifiedCompilation, projection_lowered, adapt, resolved,
    Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
