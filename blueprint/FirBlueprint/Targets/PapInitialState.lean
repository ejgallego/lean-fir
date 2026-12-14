import FirBlueprint.Targets.UnifiedFragmentPreservationCore
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The module-entry store and witness establish the unified execution state
and closure ABI alignment for arbitrary module closure tables, requiring only
that the requested allocation reserve fits above `heapBase` within Wasm32
address space. -/
theorem papInitial_state
    (sm : Fir.Wasm.Module) (wasm : Wasm.Module)
    (program : Fir.LeanIR.ImpureProgram) (provider : ConcreteExternalImpl)
    (reserve : Nat) (fits : heapBase + reserve ≤ wordModulus) :
    ExecutionState provider {} (initialStore sm wasm provider)
        (initialWitness sm.closureDispatch sm.closureDescriptors) reserve ∧
      ClosureAllocationsAbiAligned program
        (initialWitness sm.closureDispatch sm.closureDescriptors) := by
  refine ⟨⟨ConcreteRuntimeRel.moduleInitial sm.closureDispatch sm.closureDescriptors
      (cacheDeclarations sm), ?_, rfl, rfl, ⟨rfl, rfl⟩,
      ⟨show 0 < heapBase by decide, fits⟩⟩, ?_⟩
  · intro _ _ _ h
    cases h
  · exact ClosureAllocationsAbiAligned.initial program sm.closureDispatch sm.closureDescriptors

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
