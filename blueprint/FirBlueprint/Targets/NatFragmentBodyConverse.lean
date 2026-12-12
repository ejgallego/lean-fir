import FirBlueprint.Targets.NatFragmentBodyBoundary

/-! A converse on the actual entry, requiring no reserve beyond
what the entry itself certifies. -/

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

theorem checked (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (table : Table.Compatible st.host.externals)
    {q : Prediction} (read : predict? program entryName rt env = some q) :
    ∃ final value, Exact impl (sourceCodeState ctx rt env code) q final value ∧
      Classified spec entryName rt env st parameters final value q.result
        (q.bytes ≤ wordModulus - st.host.runtime.heap.heapCursor) := by
  obtain ⟨p⟩ := entryProfile source canonical
  rw [predict_eq p, Option.map_eq_some_iff] at read
  obtain ⟨⟨a,b⟩, got, rfl⟩ := read
  have space := entry.2.cacheFrame.budget.weaken (Nat.zero_le _)
  have rel := entry.2.cacheFrame.stateRelated.stateRelated
  obtain ⟨final, value, eval, outcomes⟩ :=
    runAt source canonical p spec entry.1 rel table space got
  exact ⟨_, _, exactBody p spec.toConcreteSupportedFunction provider incl eval,
    classify p spec space got Iff.rfl outcomes⟩

theorem boundary (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (table : Table.Compatible st.host.externals)
    (done : run fuel impl (sourceCodeState ctx rt env code) = .done obs)
    (returned : obs.outcome = .returned answer) :
    ∃ q final, predict? program entryName rt env = some q ∧
      q.fuel ≤ fuel ∧ obs = ReturnedObservation final answer ∧
      Exact impl (sourceCodeState ctx rt env code) q final answer ∧
      Classified spec entryName rt env st parameters final answer q.result
        (SafeThrough impl LocalCharge fuel (sourceCodeState ctx rt env code)
          (wordModulus - st.host.runtime.heap.heapCursor)) := by
  obtain ⟨q, got, enough⟩ :=
    (predict_iff source canonical spec provider incl entry).mp ⟨obs, answer, done, returned⟩
  obtain ⟨final, value, computed, result⟩ := checked source canonical spec provider incl entry table got
  have same := RunResult.done.inj (done.symm.trans ((computed.2 _).1.mpr enough))
  subst obs
  cases Outcome.returned.inj returned
  refine ⟨q, final, got, enough, rfl, computed, ?_⟩
  rw [SourceMeter.sufficient_iff (meter incl) ((computed.2 _).2.mpr enough)]
  exact result

end Body

end FirBlueprint.Targets.NatFragment
