import FirBlueprint.Targets.RootedSpine

/-! The validated entry already has a budget. A single inequality for
the constructed path suffices for exact-root executable adequacy. -/

open FirBlueprint.Contracts

namespace FirBlueprint.Targets.Rooted

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness FirTalos.Concrete

variable {program : Fir.LeanIR.ImpureProgram} {sym : Fir.Wasm.Module}
  {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {impl : ExternalImpl}
  {I : MachineState → Prop} {s t : MachineState} {root : AbiKind}
  {w : RefinementWitness} {physical : StructuredWasmState Host}

open Lean Lean.Compiler

variable {ctx : Fir.Wasm.Context} {body code : LCNF.Code .impure} {fn : Fir.Wasm.Function}
  {spec : ConcreteSupportedFunction program ctx body sym fn target hosts}
  {bytes reserve : Nat}

theorem spineExport {name : String} {st : Wasm.Store Host} {parameters : List Wasm.Value}
    (spec : ConcreteSupportedExport program ctx body sym fn target hosts name)
    (caches : ctx.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program)
    {facts rt env}
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (path : Spine ctx sym impl spec.sourceResultKind (sourceCodeState ctx rt env body) body t bytes)
    (enough : bytes ≤ reserve ∨
      ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl)
    {obs value} (done : executeStep impl t = .done obs) (returned : obs.outcome = .returned value) :
    (ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl → bytes = 0) ∧
    obs = ReturnedObservation t.runtime value ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st parameters
        (RefinedReturnPost t.runtime value spec.sourceResultKind []) := by
  have aligned := focus (spec.validatedCodeRoot caches entry.2)
    (spec.validatedCodeRoot_rootResult caches entry.2)
  obtain ⟨count, after, witness, steps, terminal, free⟩ := path.follow aligned enough
  obtain ⟨control, empty, eq⟩ := sourceExecReturned_terminal done returned
  obtain ⟨_, _, _, _, _, _, _, yielded, frames⟩ :=
    terminal.terminalYield_of_control control empty
  have targetPath : FinitePath (StructuredWasmStep target.wasmModule hosts.env) count
      (StructuredWasmState.functionEntry spec.targetFunction st (parameters ++ [])) after := by
    simpa only [List.append_nil, StructuredWasmState.functionEntry,
      concreteStructuredFunctionEntry, ← entry.1, List.take_length] using steps
  have terminates := spec.toConcreteSupportedFunction.terminatesWith_of_structuredYield
    entry.1 targetPath yielded frames empty
  exact ⟨free, by simpa only [observe, ReturnedObservation] using eq,
    spec.targetFunctionIndex, spec.exported, by simpa only [List.append_nil] using terminates⟩

end FirBlueprint.Targets.Rooted
