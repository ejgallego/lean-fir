import FirBlueprint.Targets.ObjectBudget
import FirBlueprint.Targets.ObjectHostErasure
import FirBlueprint.Targets.PapInitialState

/-! Warm-start initial-world characterization for `ObjectBoundary.Shape` at an
arbitrary external provider and arbitrary fitting address-space reserve. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension
open private closureDispatch_eq closureDescriptors_eq from FirBlueprint.Targets.ObjectModuleShape

variable (s : Shape)

/-- For any checked compilation of `s.source`, any external provider, and any
heap reserve fitting above `heapBase` within Wasm32 address space, the initial
store and witness satisfy the unified execution state, install the fixed
closure tables and initial heap cursor, emit no lazy-cache initializers,
satisfy the whole-table lazy-cache global relation, and preserve closure ABI
alignment. -/
theorem warm_initial {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation s.source = .ok compiled)
    (provider : ConcreteExternalImpl)
    (reserve : Nat) (fit : heapBase + reserve ≤ wordModulus) :
    let st := initialStore compiled.symbolic compiled.target.wasmModule provider
    let w := initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors
    ExecutionState provider {} st w reserve ∧
    st.host.closureDispatch = #[`project, `main] ∧
    st.host.closureDescriptors = #[#[.tobject]] ∧
    st.host.runtime.heap.heapCursor = heapBase ∧
    compiled.symbolic.initializers = #[] ∧
    LazyCacheGlobalsRel w compiled.symbolic {} st ∧
    ClosureAllocationsAbiAligned s.source w := by
  dsimp only
  obtain ⟨lowered, _, adapted, _⟩ := compilationEquations checked
  have same : compiled.symbolic = s.symbolic := Except.ok.inj (lowered.symm.trans s.lowered)
  obtain ⟨hState, hAligned⟩ :=
    papInitial_state compiled.symbolic compiled.target.wasmModule s.source
      provider reserve fit
  have hDispatch :
      (initialStore compiled.symbolic compiled.target.wasmModule provider).host.closureDispatch =
        #[`project, `main] := by
    change compiled.symbolic.closureDispatch = #[`project, `main]
    rw [same]
    exact closureDispatch_eq s
  have hDescriptors :
      (initialStore compiled.symbolic compiled.target.wasmModule provider).host.closureDescriptors =
        #[#[.tobject]] := by
    change compiled.symbolic.closureDescriptors = #[#[.tobject]]
    rw [same]
    exact closureDescriptors_eq s
  have hInit : compiled.symbolic.initializers = #[] := by
    rw [same]
    rfl
  exact ⟨hState, hDispatch, hDescriptors, rfl, hInit,
    LazyCacheGlobalsRel.adaptedInitial (s.cache lowered) adapted
      (initialWitness compiled.symbolic.closureDispatch compiled.symbolic.closureDescriptors)
      provider,
    hAligned⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
