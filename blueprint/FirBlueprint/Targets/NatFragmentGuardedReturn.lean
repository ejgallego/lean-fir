import FirBlueprint.Targets.NatFragmentPredictionPaid

/-! A nonvacuous observation-facing endpoint with the original entry
and result relations. Resources are scoped to this source computation. -/

open FirBlueprint.Contracts FirBlueprint.Targets.SourceSafety
open FirBlueprint.Targets.UnifiedFragment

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


namespace Body

variable {p : EntryProfile program entryName} {id : FVarId} {u v : Value} {a b fuel : Nat}
  {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness} {name : String}
  {x y : Wasm.Value} {parameters : List Wasm.Value} {impl : ExternalImpl}
  {facts : ReuseCapacityFacts} {reserve : Nat}

theorem preservation (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (actual : GuardedRun impl LocalCharge obs fuel reserve (sourceCodeState ctx rt env code))
    (returned : obs.outcome = .returned answer) :
    ∃ q final, predict? program entryName rt env = some q ∧
      q.fuel ≤ fuel ∧ q.bytes ≤ reserve ∧ obs = ReturnedObservation final answer ∧
      NatArgument final answer q.result ∧
      ConcreteExportTerminatesWith hosts.env target.wasmModule name st parameters
        (fun last results => RefinedReturnPost final answer spec.sourceResultKind [] last results ∧
          NatAddRun.read? last results = some q.result) := by
  obtain ⟨q, got, enough, fits⟩ :=
    (paid_iff source canonical spec caches provider incl entry).mp ⟨obs, actual⟩
  obtain ⟨final, value, computed, _, runs⟩ := prediction source canonical spec caches provider incl entry got
  have same := RunResult.done.inj (actual.done.symm.trans ((computed.2 _).1.mpr enough))
  subst obs
  cases Outcome.returned.inj returned
  obtain ⟨idx, after, values, last, found, result, post, decoded, outcome⟩ := runs fits
  obtain ⟨p⟩ := entryProfile source canonical
  have kind := (Source.uniqueRow p spec.toConcreteSupportedFunction).1
  have arg := NatArgument.transportHeap (after := after) computed.1 (congrArg Observation.heap result.symm)
  rw [← (shape p spec).2] at found
  refine ⟨q, after, got, enough, fits, result, arg, idx, found, 1, fun gas positive => ?_⟩
  rw [kind]
  exact ⟨_, _, (outcome gas).mpr (by omega), post, decoded⟩

end Body

end FirBlueprint.Targets.NatFragment
