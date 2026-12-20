import FirBlueprint.Contracts.SuccessfulExport
import FirBlueprint.Targets.RootedPaidBody

/-! Exact FIR fuel and executable export for the same derivation and
entry. The only resource test beyond the entry is the sum of prices. -/

open FirBlueprint.Contracts

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.Rooted

variable {program : Fir.LeanIR.ImpureProgram} {ctx : Fir.Wasm.Context}
  {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {hosts : ResolvedHosts} {impl : ExternalImpl} {rt after : RuntimeState}
  {env : Env} {decl : LCNF.LetDecl .impure} {body tail : LCNF.Code .impure} {val : Value}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {st : Wasm.Store Host} {w : RefinementWitness} {locals : Wasm.Locals}
  {s t : MachineState} {physical : StructuredWasmState Host} {reserve : Nat}
  {op : FirTalos.ExternalOperation} {kind : AbiKind} {args : List Wasm.Value}
  {shape : PureExternalResultShape}

/-- Keep the source terminal state that witnesses the target postcondition.
A named caller can prepend its entry step without reconstructing the
runtime from a returned observation. -/
theorem PaidBody.terminalExport {name : String} {steps cost : Nat}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    {facts params} (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (path : PaidBody ctx impl spec.sourceResultKind rt env body after val steps cost)
    (paid : cost ≤ reserve) :
    ∃ src, ExecSteps impl steps (sourceCodeState ctx rt env body) src ∧
      src.runtime = after ∧ src.control = .yielded val ∧ src.frames = [] ∧
      executeStep impl src = .done (ReturnedObservation after val) ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
        (fun last values => RefinedReturnPost after val spec.sourceResultKind [] last values ∧
          (Priced body → last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost)) := by
  have aligned := focus (spec.validatedCodeRoot caches entry.2)
    (spec.validatedCodeRoot_rootResult caches entry.2)
  obtain ⟨src, count, last, _, steps, rfl, done, trace, terminal, cursor⟩ := path.follow aligned paid
  obtain ⟨control, empty, _⟩ := sourceExecReturned_terminal done
    (show (ReturnedObservation src.runtime val).outcome = .returned val from rfl)
  refine ⟨src, steps, rfl, control, empty, done, spec.targetFunctionIndex, spec.exported, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, yielded, frames⟩ :=
    terminal.terminalYield_of_control control empty
  have targetPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (StructuredWasmState.functionEntry spec.targetFunction st (params ++ [])) last := by
    simpa only [List.append_nil, StructuredWasmState.functionEntry,
      concreteStructuredFunctionEntry, ← entry.1, List.take_length] using trace
  obtain ⟨_, suffix⟩ := yielded.finitePath_halted frames empty
  obtain ⟨bound,runs⟩ := StructuredWasmStep.finitePath_run_of_adapt
    spec.adapted spec.notImport spec.targetFunctionFound (targetPath.trans suffix)
  refine ⟨bound, ?_⟩
  intro fuel enough
  refine ⟨_, _, ?_, yielded.refinedReturnPost [], ?_⟩
  · simpa only [spec.singleResult, List.take_succ_cons, List.take_zero,
      List.append_nil, ← entry.1, List.drop_length] using runs fuel enough
  · intro priced
    rw [← yielded.targetStoreEq]
    exact cursor priced

theorem PaidBody.exportsWithCursor {name : String} {steps cost : Nat}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    {facts params} (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (path : PaidBody ctx impl spec.sourceResultKind rt env body after val steps cost)
    (paid : cost ≤ reserve) :
    (∀ fuel obs, run fuel impl (sourceCodeState ctx rt env body) = .done obs ↔
      steps + 1 ≤ fuel ∧ obs = ReturnedObservation after val) ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
      (fun last values => RefinedReturnPost after val spec.sourceResultKind [] last values ∧
        (Priced body → last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + cost)) := by
  obtain ⟨_, trace, _, _, _, done, targetRun⟩ :=
    path.terminalExport spec caches entry paid
  exact ⟨fun _ _ => SourceFuel.result_iff trace done, targetRun⟩

theorem PaidBody.exports {name : String} {steps cost : Nat}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    {facts params} (entry : LCNFEntryCondition spec impl facts reserve rt env st w params)
    (path : PaidBody ctx impl spec.sourceResultKind rt env body after val steps cost)
    (paid : cost ≤ reserve) :
    (∀ fuel obs, run fuel impl (sourceCodeState ctx rt env body) = .done obs ↔
      steps + 1 ≤ fuel ∧ obs = ReturnedObservation after val) ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule name st params
      (RefinedReturnPost after val spec.sourceResultKind []) := by
  obtain ⟨source,idx,found,n,run⟩ := path.exportsWithCursor spec caches entry paid
  refine ⟨source,idx,found,n,?_⟩
  intro fuel large
  obtain ⟨vs,last,success,post,_⟩ := run fuel large
  exact ⟨vs,last,success,post⟩

end FirBlueprint.Targets.Rooted
