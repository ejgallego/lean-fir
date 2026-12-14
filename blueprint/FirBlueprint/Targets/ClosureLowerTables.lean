import Fir.Wasm.Lower

open Lean Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Successful lowering populates the symbolic module's runtime-operation list
and its derived closure dispatch and descriptor tables directly from the lowered
functions. -/
theorem closureTables_of_lower
    {program : Fir.LeanIR.ImpureProgram}
    {names : Option (Array Name)}
    {sm : Fir.Wasm.Module}
    (h : Fir.Wasm.lowerWithClosureTargetFilter program names = .ok sm) :
    sm.runtimeOperations = collectRuntimeOps sm.functions ∧
      sm.closureDispatch = collectClosureDispatch sm.runtimeOperations ∧
      sm.closureDescriptors = collectClosureDescriptors sm.runtimeOperations := by
  unfold Fir.Wasm.lowerWithClosureTargetFilter at h
  dsimp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, rfl, rfl⟩
    · cases h

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
