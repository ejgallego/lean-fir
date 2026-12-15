import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.PairEntryBudget

/-! Exact closure allocation budget, lazy-cache validation facts, and initial
execution world for `ObjectBoundary.Shape`, independent of input payloads. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

variable (s : Shape)

/-- An empty generated cache has no entries to validate. -/
theorem cache {sym : Fir.Wasm.Module} (lowered : lowerSupported s.source = .ok sym) :
    LazyCacheValidationFacts sym := by
  have empty := (LazyCacheGeneratedEnvironment.initializers_of_lower
    (LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered)).trans s.source_cache
  constructor
  · rw [empty]; rfl
  · intro _ h
    simp [empty] at h

/-- Complete initial-world facts for a checked compilation of `s.source` under
an arbitrary external provider, with no hypotheses on input payloads `a, b`:
exact symbolic module agreement, 40-byte allocation reserve, empty lazy-cache
validation, initial `ExecutionState`, `ConcreteRuntimeRel` to the empty runtime,
`ClosureTablesAgree`, `AddressSpaceBudget`, and `ClosureAllocationsAbiAligned`. -/
theorem initialWorld {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation s.source = .ok compiled)
    (provider : ConcreteExternalImpl) :
    let sym := compiled.symbolic
    let st := initialStore sym compiled.target.wasmModule provider
    let w := initialWitness (closureDispatch sym) (closureDescriptors sym)
    sym = s.symbolic ∧
    Invocation.allocation = 40 ∧
    LazyCacheValidationFacts sym ∧
    ExecutionState provider {} st w Invocation.allocation ∧
    ConcreteRuntimeRel st.host.runtime w {} ∧
    ClosureTablesAgree st w ∧
    st.host.runtime.heap.AddressSpaceBudget Invocation.allocation ∧
    ClosureAllocationsAbiAligned s.source w := by
  dsimp only
  have lower := (compilationEquations checked).1
  have same : compiled.symbolic = s.symbolic := Except.ok.inj (lower.symm.trans s.lowered)
  obtain ⟨hState, hAligned⟩ :=
    papInitial_state compiled.symbolic compiled.target.wasmModule s.source
      provider Invocation.allocation (by decide)
  exact ⟨same, rfl, s.cache lower, hState, hState.related, hState.tables, hState.budget, hAligned⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
