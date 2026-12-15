import FirBlueprint.Targets.PairCalleeRow
import FirBlueprint.Targets.PairResolutionFields
import FirTalos.ConcreteTerminalCorrectness
import FirTalos.ConcreteRootResult
import FirBlueprint.Targets.PairCapturePath

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}

/-- The selected result kind of the outer export stays on the validated
stack when the active function changes. The witness is visible so the
caller can follow its closure address through the transfer. -/
def AtCode (sym : Fir.Wasm.Module) (target : AdaptedModule)
    (hosts : FirTalos.Concrete.ResolvedHosts) (w : RefinementWitness) (source : MachineState)
    (state : StructuredWasmState Host) : Prop :=
  ∃ ctx body fn, ∃ spec : ConcreteSupportedFunction q.source ctx body sym fn target hosts,
    ∃ labels initialRuntime initialStore initialWitness active expected facts rt env code store locals tape,
      spec.sourceResultKind = active ∧ active = .tobject ∧
      ∃ rel : ConcreteStructuredValidatedCodeOutcome q.source ctx body sym fn target hosts
        spec rejectExternals labels initialRuntime initialStore initialWitness
        active expected facts 0 rt env code
        store locals tape w source state,
      ConcreteStructuredValidationAgreesAtRoot .tobject rel.agrees rel.frames.validation

private theorem selected_body
    {program : Fir.LeanIR.ImpureProgram} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Fir.Wasm.Function}
    (row : ConcreteGeneratedInternalDeclaration program decl ctx code sym fn target)
    (same : program = q.source) (selected : decl = project q.first)
    (lowered : lowerSupported q.source = .ok sym) :
    row.targetFunction.body = [.localGet (if q.first then 0 else 1), .ret] := by
  subst program decl
  exact (q.callee_row row lowered).2.1

/-- At the end of the count prefix the source first pushes its saved
continuation without taking a target step. Execution then enters the
projection body with the checked root and the same witness. -/
theorem enter_projection
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts "main")
    (all : ctx.closureCandidates? = none)
    (kind : spec.sourceResultKind = .tobject)
    {startStore st : Wasm.Store Host} {w : RefinementWitness}
    {locals : Wasm.Locals} {tape : Wasm.Program} {state : StructuredWasmState Host}
    (related : ConcreteStructuredValidatedCodeOutcome q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts spec.toConcreteSupportedFunction rejectExternals []
      (q.liveHeap 1) startStore w spec.sourceResultKind none [] 0 (q.liveHeap q.owners)
      q.callerEnv (.let applyPair (.return r)) st locals tape w (q.counted q.owners []) state) :
    ∃ matchesBefore arguments entered,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env)
        (3 * (matchesBefore + 1) + arguments + 1) state entered ∧
      q.AtCode sym target hosts w q.inside entered ∧
      ∃ locals, entered.control = .running locals [.localGet (if q.first then 0 else 1), .ret] := by
  obtain ⟨site, ⟨resolution⟩⟩ :=
    (q.resolution_iff spec.contextProgram spec.localKindsExact).2 (by
      rw [all, spec.contextProgram]
      exact ⟨fun _ h => h, by simp [source, program]⟩)
  have push : executeStep rejectExternals (q.counted q.owners []) = .next q.pending := by
    simp [executeStep, q.coreStep_counted_nil]
  obtain ⟨callee, fn, row, value, rest, index, _, staged, _⟩ :=
    related.advance_saturatedCall_stage_of_step rfl site resolution
      (q.resolution_retainCapacity resolution) push
  have rooted : ConcreteStructuredValidationAgreesAtRoot .tobject staged.agrees
      staged.frames.validation := by
    rw [← kind]
    exact staged.validationAgrees.atRoot_of_empty rfl
  have transfer : executeStep rejectExternals q.pending = .next q.inside := by
    simp [executeStep, q.coreStep_pending]
  obtain ⟨entered, next, args, before, argc, runtime, path, _, calleeSpec,
      result, outcome, retained, _⟩ := staged.advance_enterAtRoot_of_step rooted transfer
  have selected := q.selected_body row spec.contextProgram
    (q.resolution_target spec.contextProgram resolution) spec.lowered
  refine ⟨before, argc, entered, path, ?_, row.targetFunction.toLocals args, ?_⟩
  · exact ⟨callee, _, fn, calleeSpec, [], runtime, next, w,
    _, some site.resultKind, [], runtime, resolution.calleeEnv, resolution.calleeCode, next,
    row.targetFunction.toLocals args, row.targetFunction.body, result,
    q.resolution_targetResultKind spec.contextProgram resolution, outcome, retained⟩
  · rw [← selected]
    exact outcome.core.core.focus.targetControlEq

/-- Return from the projection and discharge precisely the saved bind.
The caller resumes with the same witness and the original selected ABI. -/
theorem resume_projection
    {w : RefinementWitness} {state : StructuredWasmState Host}
    (inside : q.AtCode sym target hosts w q.inside state) :
    ∃ steps resumed,
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) (2 + steps) state resumed ∧
      0 < steps ∧ q.AtCode sym target hosts w q.resumed resumed := by
  obtain ⟨ctx, body, fn, spec, labels, rt0, st0, w0, active, expected, facts,
    rt, env, code, store, locals, tape, kind, rfl, rel, rooted⟩ := inside
  have control : code = .return (if q.first then x else y) :=
    Control.code.inj rel.core.core.focus.sourceControlEq.symm
  subst code
  have binding : SemanticBindingAtAbi env (if q.first then x else y) .tobject := by
    rw [← rel.core.core.focus.sourceEnvEq]
    exact q.inside_returnSemanticBinding
  have step : executeStep rejectExternals q.inside = .next q.yielded := by
    simp [executeStep, q.step_inside]
  obtain ⟨yielded, answer, physical, first, returned, stillRoot, _⟩ :=
    rel.advance_returnPreciseAtRoot_of_step kind rooted
      (rel.core.validation.admit_return binding) step
  have frame : ConcreteStructuredBindCallerAtHead q.yielded.frames :=
    ⟨r, .return r, q.callerEnv, [], [], rfl⟩
  have pop : executeStep rejectExternals q.yielded = .next q.resumed := by
    simp [executeStep, q.step_yielded]
  obtain ⟨steps, resumed, path, positive, caller, callerBody, row, callerLabels,
    runtime, start, entryW, resultKind, expectedKind, savedFacts, callerEnv, result,
    continuation, joins, tail, rest, targetTail, updated, saved, remainder, index,
    cases, count, spine, callerSpec, selected, next, retained, _⟩ :=
    returned.advance_bindCallerAtRoot_of_step stillRoot frame pop
  exact ⟨steps, resumed, first.trans path, positive, caller, callerBody, row, callerSpec,
    callerLabels, runtime, start, entryW, resultKind, expectedKind, _, rt, _, continuation,
    store, updated, rest, selected, retained.functionResult_eq_of_empty rfl, next, retained⟩

/-- The caller's final return gives the executable postcondition. The
target may still have administrative labels to unwind. -/
theorem finish_projection
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts "main")
    (arity : q.inputs.length = spec.targetFunction.numParams)
    {w : RefinementWitness} {state : StructuredWasmState Host} {count : Nat}
    (path : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (concreteStructuredFunctionEntry spec.targetFunction
        (initialStore sym target.wasmModule) q.inputs) state)
    (resumed : q.AtCode sym target hosts w q.resumed state) :
    ConcreteExportTerminatesWith hosts.env target.wasmModule "main"
      (initialStore sym target.wasmModule) q.inputs
      (RefinedReturnPost q.consumed q.answer .tobject []) := by
  obtain ⟨caller, callerBody, fn, activeSpec, labels, rt0, st0, w0, active, expected, facts,
    rt, env, code, store, locals, tape, kind, rfl, rel, rooted⟩ := resumed
  have control : code = .return r := Control.code.inj rel.core.core.focus.sourceControlEq.symm
  subst code
  have binding : SemanticBindingAtAbi env r .tobject := by
    rw [← rel.core.core.focus.sourceEnvEq]
    exact q.resumed_returnSemanticBinding
  have step : executeStep rejectExternals q.resumed = .next q.finished := by
    simp [executeStep, q.step_resumed]
  obtain ⟨done, value, physical, last, yieldFocus, sourceFrames, targetFrames⟩ :=
    rel.advance_returnYieldAtRoot_of_step kind rooted
      (rel.core.validation.admit_return binding) step rfl
  have sameValue : value = q.answer := Control.yielded.inj yieldFocus.sourceControlEq.symm
  have sameRuntime : rt = q.consumed := yieldFocus.sourceRuntimeEq.symm
  subst value rt
  have frames := rel.frames.supported
  rw [← targetFrames] at frames
  refine spec.terminatesWith_of_structuredYield (count := count + 2) arity ?_ yieldFocus frames sourceFrames
  simpa only [StructuredWasmState.functionEntry, ← arity, List.take_length,
    concreteStructuredFunctionEntry] using path.trans last

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
