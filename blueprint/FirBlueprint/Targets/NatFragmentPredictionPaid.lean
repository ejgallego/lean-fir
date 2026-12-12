import FirBlueprint.Targets.NatFragmentPrediction

/-! The prediction determines the least reserve satisfying source
safety, and that reserve suffices for the actual decoded export. -/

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

variable {q : Prediction}

theorem meter (incl : ExternalReplay.Included impl validationExternals) :
    SourceMeter.Exact impl localCharge? LocalCharge :=
  fun step => localCharge?_exact (incl.advance step)

theorem prediction (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters)
    (read : predict? program entryName rt env = some q) :
    ∃ final value, Exact impl (sourceCodeState ctx rt env code) q final value ∧
      (∀ k ≥ q.fuel, ∀ n, SafeThrough impl LocalCharge k (sourceCodeState ctx rt env code) n ↔
        q.bytes ≤ n) ∧
      (q.bytes ≤ reserve → Provider.Decoded target hosts entryName st parameters
        (ReturnedObservation final value) value q.result) := by
  obtain ⟨p⟩ := entryProfile source canonical
  cases Source.selectedBody p spec.toConcreteSupportedFunction
  cases (shape p spec).2
  rw [predict_eq p, Option.map_eq_some_iff] at read
  obtain ⟨⟨a,b⟩, got, rfl⟩ := read
  have rel := entry.2.cacheFrame.stateRelated.stateRelated
  obtain ⟨final, value, eval⟩ := evaluate rel.1.heap.locationsBeforeNext got
  have computed := exactBody p spec.toConcreteSupportedFunction provider incl eval
  refine ⟨_, _, computed, fun k enough n => ?_, ?_⟩
  · exact SourceMeter.sufficient_iff (meter incl) ((computed.2 k).2.mpr enough)
  · have eq : sourceCodeState ctx rt env p.code = bodyState program rt env p.code := by
      simp [sourceCodeState, bodyState, spec.contextProgram]
    have charged := (eval.2 _).2.mpr (Nat.le_refl _)
    rw [← eq] at charged
    exact (Provider.decodeBody source canonical p spec caches provider entry eval.1.1 charged).2

theorem paid_iff (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames program)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters) :
    (∃ obs, GuardedRun impl LocalCharge obs fuel reserve (sourceCodeState ctx rt env code)) ↔
      ∃ q, predict? program entryName rt env = some q ∧ q.fuel ≤ fuel ∧ q.bytes ≤ reserve := by
  constructor
  · rintro ⟨obs, done, ⟨value, returned⟩, safe⟩
    obtain ⟨q, got, enough⟩ := (predict_iff source canonical spec provider incl entry).mp
      ⟨obs, value, done, returned⟩
    obtain ⟨_, _, _, least, _⟩ := prediction source canonical spec caches provider incl entry got
    exact ⟨q, got, enough, (least _ enough _).mp safe⟩
  · rintro ⟨q, got, enough, fits⟩
    obtain ⟨_, _, computed, least, _⟩ := prediction source canonical spec caches provider incl entry got
    exact ⟨_, (computed.2 _).1.mpr enough, ⟨_, rfl⟩, (least _ enough _).mpr fits⟩

end Body

end FirBlueprint.Targets.NatFragment
