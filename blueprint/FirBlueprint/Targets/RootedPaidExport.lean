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
  have aligned := focus (spec.validatedCodeRoot caches entry.2)
    (spec.validatedCodeRoot_rootResult caches entry.2)
  obtain ⟨src, count, last, _, steps, rfl, done, trace, terminal⟩ := path.follow aligned paid
  refine ⟨fun _ _ => SourceFuel.result_iff steps done, spec.targetFunctionIndex, spec.exported, ?_⟩
  obtain ⟨control, empty, _⟩ := sourceExecReturned_terminal done
    (show (ReturnedObservation src.runtime val).outcome = .returned val from rfl)
  obtain ⟨_, _, _, _, _, _, _, yielded, frames⟩ :=
    terminal.terminalYield_of_control control empty
  have targetPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (StructuredWasmState.functionEntry spec.targetFunction st (params ++ [])) last := by
    simpa only [List.append_nil, StructuredWasmState.functionEntry,
      concreteStructuredFunctionEntry, ← entry.1, List.take_length] using trace
  simpa only [List.append_nil] using spec.toConcreteSupportedFunction.terminatesWith_of_structuredYield
    entry.1 targetPath yielded frames empty

end FirBlueprint.Targets.Rooted
