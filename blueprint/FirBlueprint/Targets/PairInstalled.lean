import FirBlueprint.Targets.PairCaptureCompile
import FirBlueprint.Targets.PairGeneratedRoot

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)
  {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}

/-- The caller code just after storing the new closure. -/
def suffix := rcPrefix c q.steps (.let applyPair (.return r))

/-- The allocation theorem, instantiated on the generated caller, fixes
both the written word and the identity of the new allocation descriptor. -/
theorem installed
    (spec : ConcreteSupportedExport q.source ctx (body q.steps) sym
      (entryRow q.steps) target hosts "main")
    {tape : Wasm.Program}
    (adapts : instructions sym (entryRow q.steps) []
      [.localGet u, .call (.runtime (partialOp `project))] = .ok tape)
    (size : sym.imports.size ≤ UInt32.size)
    (entry : LCNFEntryCondition spec rejectExternals [] allocation {} q.parameters
      (initialStore sym target.wasmModule)
      (initialWitness sym.closureDispatch sym.closureDescriptors) q.inputs) :
    let startStore := initialStore sym target.wasmModule
    let w := initialWitness sym.closureDispatch sym.closureDescriptors
    let locals := spec.targetFunction.toLocals q.inputs.reverse
    ∃ (next : Wasm.Store Host) (updated : Wasm.Locals) (w' : RefinementWitness)
      (physical : List Wasm.Value) (word : Word32),
      (partialApplyFn `project 2 1 #[.tobject] .tobject).invoke startStore physical =
        .Return [.i32 (UInt32.ofNat word.value)] next ∧
      locals.set? 2 (.i32 (UInt32.ofNat word.value)) = some updated ∧
      w' = w.bindClosure 0 word `project 2 #[.tobject] ∧
      ExecutionState rejectExternalImpl (q.liveHeap 1) next w' 0 ∧
      ClosureAllocationsAbiAligned ctx.program w' ∧
      FirTalos.Concrete.CallLetStepSimulates ctx (entryRow q.steps) target.wasmModule
        hosts.env rejectExternals capture q.suffix tape {} (q.liveHeap 1)
        q.parameters (.object (.heap 0)) startStore next locals updated 2 w w' := by
  have found : ctx.program.findDecl? (project q.first).name = some (project q.first) := by
    rw [spec.contextProgram]
    rfl
  have aligns := entry.2.cacheFrame.1.1.1.2.2.1
  have width : (functionBindings (entryRow q.steps)).length =
      (spec.targetFunction.toLocals q.inputs.reverse).params.length +
      (spec.targetFunction.toLocals q.inputs.reverse).locals.length := by
    rw [aligns.1, aligns.2]
    rfl
  have related := entry.2.cacheFrame.stateRelated.stateRelated
  have compiles := q.capture_compileLetValue spec.contextProgram spec.localKindsExact
  have result := q.capture_result_local spec.localKindsExact
  have operands := papOperands_regular (target := project q.first) q.capture_regular
    (q.capture_compileArgs spec.localKindsExact) q.capture_evalArgs
  obtain ⟨index, next, updated, w', slot, _, post, abi, _, _, _,
      ⟨physical, word, invoke, write, binding⟩, sim⟩ :=
    compiledPap_allocation (pap := capture) (reserve := 0)
      spec.toConcreteSupportedFunction rfl found compiles adapts
      (by change checkedAbiKind ty = .ok .tobject; rfl) result
      (.inr rfl) operands q.capture_evalArgs
      (by change 2 < UInt32.size; decide)
      (q.capture_refines spec.contextProgram) width related.2.2 entry.2.2 rfl rfl size
      (papInitial_state sym target.wasmModule q.source rejectExternalImpl allocation (by decide)).1
  have slotEq : index = 2 := Option.some.inj (slot.symm.trans rfl)
  subst index
  exact ⟨next, updated, w', physical, word, invoke, write, binding, post, abi,
    sim rejectExternals q.suffix⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
