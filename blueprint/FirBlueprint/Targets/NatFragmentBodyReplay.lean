import FirBlueprint.Targets.ExternalReplay
import FirBlueprint.Targets.NatFragmentBodySlots

/-! Return agreement in both directions for every body environment.
In particular the dispatcher restricted to addition can be used
throughout the theorem, including for the source run. -/

open FirBlueprint.Contracts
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

theorem included (specification : impl.Implements NatAddResponse) :
    ExternalReplay.Included impl validationExternals := by
  intro req rt response called
  have good := specification _ _ _ called
  obtain ⟨a, b, inputs, eq⟩ := good
  exact (validation_natAdd_iff inputs.1).mpr ⟨a, b, inputs, eq⟩

theorem path {s t : MachineState} {k : AbiKind} {bytes : Nat}
    (route : Rooted.Spine ctx sym impl k s code t bytes) (done : executeStep impl t = .done obs) :
    ExecEvaluates impl s obs := by
  induction route with
  | ret _ step => exact ⟨1, _, .step step (.refl _), done⟩
  | direct _ step _ ih =>
    obtain ⟨n, _, steps, terminal⟩ := ih done
    exact ⟨n+1, _, .step step steps, terminal⟩
  | external _ prep call restore _ ih =>
    obtain ⟨n, _, steps, terminal⟩ := ih done
    exact ⟨n+3, _, .step prep (.step call (.step restore steps)), terminal⟩

theorem realizes (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (provider : Source.ProvidesAdd impl)
    (ok : Returns obs (sourceCodeState ctx rt env code)) :
    ExecEvaluates impl (sourceCodeState ctx rt env code) obs := by
  obtain ⟨evaluated, value, returned⟩ := ok
  obtain ⟨_, _, route, done, _⟩ := Source.bodyRoute p provider spec evaluated returned
  exact path route done

theorem runs_iff (p : EntryProfile program entryName)
    (spec : ConcreteSupportedFunction program ctx code sym fn target hosts)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (returned : obs.outcome = .returned answer) :
    run fuel impl (sourceCodeState ctx rt env code) = .done obs ↔
      run fuel validationExternals (bodyState program rt env p.code) = .done obs := by
  have eq : sourceCodeState ctx rt env code = bodyState program rt env p.code := by
    simp [sourceCodeState, bodyState, spec.contextProgram, Source.selectedBody p spec]
  rw [← eq]
  constructor
  · intro done
    exact (incl.replay (run_done_sound _ _ _ _ done) returned localCharge? fuel).1.symm.trans done
  · intro done
    have result := realizes p spec provider ⟨run_done_sound _ _ _ _ done, _, returned⟩
    exact (incl.replay result returned localCharge? fuel).1.trans done

theorem success_iff (p : EntryProfile program entryName)
    (spec : ConcreteSupportedExport program ctx code sym fn target hosts name)
    (provider : Source.ProvidesAdd impl)
    (incl : ExternalReplay.Included impl validationExternals)
    (entry : LCNFEntryCondition spec impl facts reserve rt env st w parameters) :
    (∃ obs value, run fuel impl (sourceCodeState ctx rt env code) = .done obs ∧
      obs.outcome = .returned value) ↔ advances code + 1 ≤ fuel ∧
        (decode? program entryName rt (left p env) (right p env)).isSome := by
  have rel := entry.2.cacheFrame.stateRelated.stateRelated
  obtain ⟨_, _, _, aligned⟩ := slots p spec entry.1 rel
  conv_rhs => rw [Source.selectedBody p spec.toConcreteSupportedFunction]
  rw [← returns_iff rel.1.heap.locationsBeforeNext (aligned.prior rel.1)]
  constructor
  · rintro ⟨obs, value, raw, returned⟩
    exact ⟨obs, value, (runs_iff p spec.toConcreteSupportedFunction provider incl returned).mp raw,
      returned⟩
  · rintro ⟨obs, value, raw, returned⟩
    exact ⟨obs, value, (runs_iff p spec.toConcreteSupportedFunction provider incl returned).mpr raw,
      returned⟩

end Body

end FirBlueprint.Targets.NatFragment
