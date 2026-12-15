import FirBlueprint.Targets.WarmCapture
import FirBlueprint.Targets.WarmFailure
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

/-- On a represented input at the installed tables the forty-byte reserve
is necessary and sufficient for the first import to return. -/
theorem capture_iff_fits {provider : ConcreteExternalImpl} {st : Wasm.Store Host}
    {w : RefinementWitness} {a : UInt64} {ax : Wasm.Value}
    (state : ExecutionState provider {} st w 0)
    (dispatch : st.host.closureDispatch = #[`project, `main])
    (descriptors : st.host.closureDescriptors = #[#[.tobject]])
    (left : PhysicalValueRel w .tobject ax (.object (.tagged a))) :
    (∃ result live, partialApplyStep `project 2 1 #[.tobject] .tobject st [ax] =
      .Return result live) ↔ st.host.runtime.heap.heapCursor + 40 ≤ wordModulus := by
  constructor
  · rintro ⟨_, _, invoked⟩
    exact partialApplyStep_project_return_heapCursor_le invoked
  · intro space
    have funded : ExecutionState provider {} st w 40 :=
      { state with budget := ⟨state.budget.cursorPositive, space⟩ }
    obtain ⟨live, addr, invoked, _⟩ :=
      warm_capture provider a a st w ax funded dispatch descriptors left
    exact ⟨_, live, invoked⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
