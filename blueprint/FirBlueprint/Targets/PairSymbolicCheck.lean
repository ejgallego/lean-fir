import FirBlueprint.Targets.PairRuntimeIndex
import FirBlueprint.Targets.PairScheduleDeclarations
import FirBlueprint.Targets.PairScheduleResolve
import FirBlueprint.Targets.PairScheduleCountFlow
import FirBlueprint.Targets.PairScheduleDispatchFlow
import FirBlueprint.Targets.PairScheduleBodyFlow
import FirBlueprint.Targets.PairShapeCheck
import FirBlueprint.Targets.PairModuleValidation
import Batteries.Tactic.OpenPrivate

open Lean Fir.Wasm
open private validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open private pairForM_ok from FirBlueprint.Targets.PairModuleValidation

namespace Invocation

variable (q : Invocation)

/-- The checker's actual index contains the two declaration signatures,
all eight dispatch operations, and each scheduled count operation. -/
theorem entry_schedule_valid :
    validateFunction q.symbolicModule (entryRow q.steps) = .ok () := by
  apply q.validateEntryRow (q.checkIndex_callSignature?_partialOp (.inl rfl))
  · exact checkInstructions_countCode q.countCheckContext_localKind_c
      (fun _ _ h => q.checkIndex_callSignature?_step h)
  · exact checkInstructions_dispatch q.countCheckContext_localKind_c
      q.countCheckContext_localKind_p q.countCheckContext_localKind_r
      (q.checkIndex_callSignature?_closureMatches (.inl rfl) (.inl rfl))
      (q.checkIndex_callSignature?_closureMatches (.inl rfl) (.inr rfl))
      (q.checkIndex_callSignature?_partialOp (.inl rfl))
      (q.checkIndex_callSignature?_fieldOp (.inl rfl))
      (q.checkIndex_callSignature?_closureMatches (.inr rfl) (.inl rfl))
      (q.checkIndex_callSignature?_closureMatches (.inr rfl) (.inr rfl))
      (q.checkIndex_callSignature?_partialOp (.inr rfl))
      (q.checkIndex_callSignature?_fieldOp (.inr rfl))
      q.checkIndex_callSignature_project q.checkIndex_callSignature_main

/-- Full symbolic validation for either projection and any balanced
reference count schedule. No declaration or host validation is assumed. -/
theorem schedule_valid :
    validateModule q.symbolicModule = .ok () := by
  have shape := q.schedule_shape
  unfold validateModuleShape at shape
  simp only [validateModule, shape, q.lazyCacheInitializers_valid, Bind.bind, Except.bind]
  exact pairForM_ok q.projectRow_valid q.entry_schedule_valid

end Invocation
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
