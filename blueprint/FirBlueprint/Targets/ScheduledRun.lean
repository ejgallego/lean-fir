import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.ScheduledRelation
import FirBlueprint.Targets.ScheduledEntry
import FirBlueprint.Targets.CheckedProjectionReturn
import FirBlueprint.Targets.PipelineSelect
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

/-- A represented input pair suffices for exact execution. In particular
the caller may share an allocation across two equal tags. -/
theorem scheduled_run (q : Invocation) {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled)
    (size : compiled.symbolic.imports.size ≤ UInt32.size)
    {provider : ConcreteExternalImpl} {st : Wasm.Store Host} {w : RefinementWitness}
    {lhs rhs : Wasm.Value}
    (state : ExecutionState provider {} st w 40)
    (aligned : ClosureAllocationsAbiAligned q.source w)
    (dispatch : w.closureDispatch = compiled.symbolic.closureDispatch)
    (descriptors : w.closureDescriptors = compiled.symbolic.closureDescriptors)
    (left : PhysicalValueRel w .tobject lhs q.left)
    (right : PhysicalValueRel w .tobject rhs q.right) :
    ∃ (next : Wasm.Store Host) (w' : RefinementWitness) (out : Wasm.Value),
      ExecutionState provider q.consumed next w' 0 ∧ w.Extends w' ∧
      PhysicalValueRel w' .tobject out q.answer ∧
      (∀ externals fuel obs, runProgram fuel externals q.source `main q.args = .done obs ↔
        q.steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer) ∧
      (∀ externals fuel, (∃ state, runProgram fuel externals q.source `main q.args =
        .outOfFuel state) ↔ fuel < q.steps.length + 8) ∧
      ∀ tail, ConcreteExportTerminatesWith compiled.hosts.env compiled.target.wasmModule "main"
        st (rhs :: lhs :: tail) (ExactReturnPost next out tail) := by
  have kinds : ∀ t ∈ (project q.first).params, abiKind? t.type = .ok (some .tobject) := by
    change ∀ t ∈ #[param x ty, param y ty], _
    simp
    exact ⟨rfl, rfl⟩
  obtain ⟨_, env, captures, values, bindEq, _, evaluated, arguments, value, next, witness, out,
      projectionResult, post, ext, relation, returned, cutoff, exported⟩ :=
    checked_projection_return_at (entryKind := .tobject) (callKind := .tobject)
      (reserve := 0) (entry := entry q.steps) (target := project q.first)
      (pap := capture) (decl := applyPair) (fixed := #[.fvar u]) (args := #[.fvar p])
      (id := if q.first then x else y) (steps := q.steps) (actuals := q.args)
      (inputs := [rhs, lhs]) checked q.scheduled_closureFlowSafe rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) rfl rfl ⟨.tobject, rfl, rfl⟩ rfl
      (object_call_row_fits (by
        intro t ht
        obtain ⟨i, _, rfl⟩ := Array.mem_extract_iff_getElem.mp ht
        exact declarationParamKind?_of_return (id := if q.first then x else y)
          rfl (kinds _ (Array.getElem_mem _)))
        (by simp) (by simp) (show 2 ≤ 2 from Nat.le_refl _))
      rfl (entry_declarationParameterKinds? q.first q.steps)
      rfl (.cons left (.cons right .nil)) q.balanced
      (show 2 < UInt32.size by decide) size state aligned dispatch descriptors
  obtain ⟨bound, _, _, first, _⟩ := q.scheduled_parameters_bindParams_evalArgs
  obtain ⟨_, _, _, _, _, second, _⟩ := q.scheduled_callerEnv_evalArgs
  have same : q.parameters = env := Except.ok.inj (bound.symm.trans bindEq)
  subst env
  have captured : #[q.left] = captures := Except.ok.inj (first.symm.trans evaluated)
  have supplied : #[q.right] = values := Except.ok.inj (second.symm.trans arguments)
  subst captures values
  have position := projectionResult.position
  have selected : value = q.answer := by
    have ps : (project q.first).params = #[param x ty, param y ty] := rfl
    unfold answer
    split <;> rename_i h
    · simp only [h, ↓reduceIte] at position
      exact projection_selected_first ps (by decide) rfl rfl position
    · simp only [h] at position
      exact projection_selected_second ps (by decide) rfl rfl rfl position
  subst value
  refine ⟨next, witness, out, post, ext, relation, returned, cutoff, ?_⟩
  rw [← mainPrinted]
  exact exported

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
