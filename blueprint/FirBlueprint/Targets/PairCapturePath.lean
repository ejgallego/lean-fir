import FirBlueprint.Targets.PairDescriptor
import FirBlueprint.Targets.PairRetained
import FirBlueprint.Targets.PairCaptureLet
import FirBlueprint.Targets.PairCaptureStore
import FirBlueprint.Targets.PairCaptureSlot
import FirBlueprint.Targets.PairCaptureFlat
import FirBlueprint.Targets.PairCaptureCompile
import FirBlueprint.Targets.PairCaptureValidation
import FirBlueprint.Targets.PairCaptureOwnership
import FirBlueprint.Targets.PairCaptureCache
import FirBlueprint.Targets.PairRestart
import FirBlueprint.Targets.PairCaptureTape
import FirBlueprint.Targets.PairInstalled
import FirBlueprint.Targets.PairGeneratedRoot

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}


/-- Exact execution prefix and checkpoint for the rest of the caller. -/
def Captured (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
    (entryRow q.steps) target hosts "main") : Prop :=
    ∃ next updated rest w' state,
      spec.targetFunction.body = [.localGet 0, .call 0, .localSet 2] ++ rest ∧
      FinitePath (StructuredWasmStep target.wasmModule hosts.env) 3
        (concreteStructuredFunctionEntry spec.targetFunction
          (initialStore sym target.wasmModule) q.inputs) state ∧
      Wasm.Locals.get updated 2 = some (.i32 (UInt32.ofNat heapBase)) ∧
      next.host.runtime.heap.heapCursor = heapBase + 40 ∧
      w' ≠ initialWitness sym.closureDispatch sym.closureDescriptors ∧
      ConcreteStructuredValidatedCodeOutcome q.source ctx (body q.steps) sym
        (entryRow q.steps) target hosts spec.toConcreteSupportedFunction rejectExternals []
        (q.liveHeap 1) next w' spec.sourceResultKind none [] 0 (q.liveHeap 1)
        q.callerEnv q.suffix next updated rest w' (q.counted 1 q.steps) state

/-- Execute the three generated instructions. Resume structured validation
with the actual descriptor table and heap after the store to slot two. -/
theorem capture_path
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts "main")
    (caches : ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames q.source)
    (size : sym.imports.size ≤ UInt32.size)
    (entry : LCNFEntryCondition spec rejectExternals [] allocation {} q.parameters
      (initialStore sym target.wasmModule)
      (initialWitness sym.closureDispatch sym.closureDescriptors) q.inputs) :
    q.Captured spec := by
  have root := spec.validatedCodeRoot (parameters := q.inputs) caches entry.2
  have eq : sourceCodeState ctx {} q.parameters (body q.steps) = q.initialBody := by
    simp [sourceCodeState, initialBody, spec.contextProgram]
  rw [eq] at root
  have focus := root.core.core.focus
  obtain ⟨valueCode, tape, rest, idx, compiled, adapted, found, continuation, whole⟩ :=
    CodeAdaptedWithSuffix.let_eq (decl := capture) (continuation := q.suffix) focus.adapted
  cases Except.ok.inj (compiled.symm.trans
    (q.capture_compileLetValue spec.contextProgram spec.localKindsExact))
  have slot : idx = 2 := Option.some.inj (found.symm.trans rfl)
  subst idx
  obtain ⟨next, updated, w', physical, word, invoke, write, binding, post, abi, sim⟩ :=
    q.installed spec adapted size entry
  have before := focus.frameAligned
  obtain ⟨paramsEq, localsLen, valuesEq, read2, _, _, _⟩ :=
    set_capture_slot before.1 before.2 write
  have aligned : ConcreteLocalFrameAligned (entryRow q.steps) (q.liveHeap 1)
      q.callerEnv next updated w' := ⟨by rw [paramsEq]; exact before.1, localsLen⟩
  obtain ⟨_, globals, _, _, cursor, wordEq⟩ :=
    partialApplyFn_return_store_and_cursor focus.stateRelated.1.heap.frontier invoke
  have cache := q.liveHeap_cacheGlobalsRel (wasm := target.wasmModule) (w := w')
    (n := 1) spec.lowered globals
  have frame := rejectExternalsCacheAbiFrame (ctx := ctx) sim.2.2.1 aligned
    post.tables post.budget cache abi
  have flat := (capture_flat spec.toConcreteSupportedFunction adapted 2).1
  have letSim := q.capture_letStepSimulates spec.contextProgram sim
  have literal := (q.capture_tape spec.toConcreteSupportedFunction adapted).1
  unfold body at focus
  obtain ⟨src, state, step, path, after, _, _, frames⟩ :=
    focus.advance_flatLet (externals := rejectExternals) whole continuation flat letSim aligned
  simp only [executeStep, q.initialBody_step] at step
  cases step
  rw [← valuesEq] at after
  have validation := q.capture_continuation_aligned root.core.validation
  have restarted := validatedCodeRestart spec.toConcreteSupportedFunction caches
    after rfl frames validation frame
  rw [literal] at whole path
  rw [wordEq] at read2
  refine ⟨next, updated, rest, w', state, whole, path, read2, cursor, ?_, restarted⟩
  intro unchanged
  rw [unchanged] at restarted
  exact q.counted_no_initial_outcome 1 q.steps restarted

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

/-- All the parameters of the checkpoint arise from checked compilation. -/
theorem checked_capture {compiled : UnifiedCompilation}
    (checked : checkUnifiedCompilation q.source = .ok compiled)
    (bound : q.steps.length + 9 ≤ UInt32.size)
    (ha : q.a.toNat ≤ maxImmediatePayload) (hb : q.b.toNat ≤ maxImmediatePayload) :
    ∃ ctx, ∃ spec : ConcreteSupportedExport q.source ctx (body q.steps) compiled.symbolic
        (entryRow q.steps) compiled.target compiled.hosts "main",
      ctx.closureCandidates? = none ∧ spec.sourceResultKind = .tobject ∧ q.Captured spec := by
  obtain ⟨ctx, row, spec, _, _, kind, table, entry⟩ := q.generated_entry checked ha hb
  obtain ⟨lowered, size⟩ := q.lowered_schedule
  have same := Except.ok.inj ((compilationEquations checked).1.symm.trans lowered)
  have fits : compiled.symbolic.imports.size ≤ UInt32.size := by
    rw [same]
    exact size.trans bound
  exact ⟨ctx, spec, table, kind, q.capture_path spec row.contextCaches fits entry⟩

/-- Both projection bodies reach the checkpoint for every encodable input pair. -/
theorem projection_capture (first : Bool) :
    ∃ compiled, checkUnifiedCompilation (program first schedule) = .ok compiled ∧
      ∀ a b : UInt64, a.toNat ≤ maxImmediatePayload → b.toNat ≤ maxImmediatePayload →
      let request : Invocation := ⟨first, schedule, a, b, 1, rfl⟩
      ∃ ctx, ∃ spec : ConcreteSupportedExport request.source ctx (body schedule)
          compiled.symbolic (entryRow schedule) compiled.target compiled.hosts "main",
        request.Captured spec := by
  obtain ⟨compiled, checked, _⟩ := projection_accepted first
  refine ⟨compiled, checked, ?_⟩
  intro a b ha hb
  let request : Invocation := ⟨first, schedule, a, b, 1, rfl⟩
  obtain ⟨ctx, spec, _, _, path⟩ :=
    request.checked_capture checked (by change 2 + 9 ≤ UInt32.size; decide) ha hb
  exact ⟨ctx, spec, path⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
