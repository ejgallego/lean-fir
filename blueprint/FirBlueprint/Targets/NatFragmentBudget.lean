import FirBlueprint.Targets.NatFragmentSpine
import FirBlueprint.Targets.NatFragmentRooted

/-! The invocation's own frame pays the exact charge of a successful
body run. The uniform address law would force that charge to be zero.
Neither a semantic operand premise nor global admission is needed. -/

open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Source

variable {impl : ExternalImpl} {hosts : ResolvedHosts} {name : String} {w : RefinementWitness}
  {parameters : List Wasm.Value} {st : Wasm.Store Host} {facts : ReuseCapacityFacts} {reserve : Nat}

theorem bodyRoute (p : EntryProfile program entryName) (provider : ProvidesAdd impl)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (evaluated : ExecEvaluates validationExternals (sourceCodeState ctx rt env code) obs)
    (returned : obs.outcome = .returned answer) :
    ∃ last bytes, Rooted.Spine ctx sym impl spec.sourceResultKind
        (sourceCodeState ctx rt env code) code last bytes ∧
      executeStep impl last = .done obs ∧
      SourceMeter.measure validationExternals localCharge? (advances code + 1)
        (sourceCodeState ctx rt env code) = some (.done obs, bytes) := by
  obtain ⟨kind, locals⟩ := uniqueRow p spec
  have eq := selectedBody p spec
  have state : sourceCodeState ctx rt env code = bodyState program rt env p.code := by
    simp [sourceCodeState, bodyState, spec.contextProgram, eq]
  rw [state] at evaluated
  rw [kind, state, eq]
  exact routed p provider spec.contextProgram locals ⟨evaluated, answer, returned⟩

theorem paidReturn (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (provider : ProvidesAdd impl)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (evaluated : ExecEvaluates validationExternals (sourceCodeState ctx rt env code) obs)
    (returned : obs.outcome = .returned answer) :
    ∃ bytes,
      SourceMeter.measure validationExternals localCharge? (advances code + 1)
        (sourceCodeState ctx rt env code) = some (.done obs, bytes) ∧
      (ConcreteStructuredCurrentStepAddressSpaceSafety program sym target hosts impl →
        bytes = 0) ∧
      (bytes ≤ reserve → ∃ final, obs = ReturnedObservation final answer ∧
        ConcreteExportTerminatesWith hosts.env target.wasmModule name st parameters
          (RefinedReturnPost final answer spec.sourceResultKind [])) := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨last, bytes, path, done, metered⟩ :=
    bodyRoute p provider spec.toConcreteSupportedFunction evaluated returned
  refine ⟨bytes, metered, fun law => ?_, fun enough => ?_⟩
  · exact (Rooted.spineExport spec caches entry path (.inr law) done returned).1 law
  · exact ⟨last.runtime,
      (Rooted.spineExport spec caches entry path (.inl enough) done returned).2⟩

end Source

end FirBlueprint.Targets.NatFragment
