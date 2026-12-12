import FirBlueprint.Targets.UnboxRefutation

/-! Characterize exactly which entry frames suffice for each generated
reader, using the original observation and postcondition. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry

open private kindOfPhysical from FirBlueprint.Targets.UnboxExport

variable {kind : BoxedScalarKind} {ctx sym fn target hosts}
  (spec : ConcreteSupportedExport (program kind) ctx (body kind) sym fn target hosts name.toString)
  {impl : ExternalImpl} {runtime : RuntimeState} {locals : Env}

theorem body_iff {context : Fir.Wasm.Context} {obs : Observation} {v : Value}
    (returned : obs.outcome = .returned v) :
    ExecEvaluates impl (sourceCodeState context runtime locals (body kind)) obs ↔
      ∃ object, lookup locals input = some object ∧
        unbox runtime kind.semanticType object = .ok v ∧ obs = ReturnedObservation runtime v := by
  constructor
  · intro done
    obtain ⟨threshold, all⟩ := SourceFuel.evaluates_iff_eventually_done.mp done
    have enough := all (threshold + 3) (by omega)
    cases found : lookup locals input with
    | none =>
      simp [run, executeStep, coreStep, evalLetValue, lookupValue, body, binder,
        sourceCodeState, found, fail, Bind.bind, Except.bind] at enough
      subst obs
      contradiction
    | some object =>
      cases read : unbox runtime kind.semanticType object with
      | error err =>
        simp [run, executeStep, coreStep, evalLetValue, lookupValue, body, binder,
          sourceCodeState, found, read, fail, Bind.bind, Except.bind] at enough
        subst obs
        contradiction
      | ok actual =>
        simp [run, executeStep, coreStep, evalLetValue, lookupValue, body, binder,
          sourceCodeState, found, read, Bind.bind, Except.bind, Pure.pure, Except.pure] at enough
        subst obs
        have eq : actual = v := Outcome.returned.inj returned
        subst actual
        exact ⟨_, rfl, read, rfl⟩
  · rintro ⟨object, found, read, rfl⟩
    apply run_done_sound _ _ 3
    simp [run, executeStep, coreStep, evalLetValue, lookupValue, body, binder,
      sourceCodeState, found, read, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl

/-- The precise extra condition at one arbitrary entry. No conditions
are imposed when lookup or unbox fails, since the source cannot return. -/
theorem successfulEntry_iff {facts remaining initial w parameters}
    (entry : LCNFEntryCondition spec impl facts remaining runtime locals initial w parameters) :
    Typed (single input kind) runtime locals ↔
      ∀ (obs : Observation) (v : Value),
        ExecEvaluates impl (sourceCodeState ctx runtime locals (body kind)) obs →
        obs.outcome = .returned v →
        ∃ result, obs = ReturnedObservation result v ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule name.toString
            initial parameters (RefinedReturnPost result v spec.sourceResultKind []) := by
  constructor
  · intro typed obs v evaluation returned
    obtain ⟨obj, found, read, rfl⟩ := (body_iff returned).mp evaluation
    have mem := Array.mem_of_find?_eq_some spec.sourceDeclarationFound
    simp [program] at mem
    have shape := selected spec.toConcreteSupportedFunction mem
    have source : SourceLetResult ctx runtime locals (binder kind) runtime v := by
      simp [SourceLetResult, evalLetValue, binder, lookupValue, found, read, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
    have run : Spine (single input kind) ctx impl runtime locals (body kind) runtime v 0 :=
      .letValue shape source (.ret (lookup_bind_self ..))
    have inv : Frame (fun _ _ _ => True) (single input kind) fn 0 runtime locals initial
        (spec.targetFunction.toLocals parameters.reverse) w :=
      ⟨entry.2.cacheFrame.1.1.1.2.2.1, trivial, typed⟩
    obtain ⟨_, k, i, exp, fuel, runs⟩ := spineExport (parameters := parameters)
      spec run entry.2.cacheFrame.stateRelated.stateRelated inv entry.1 []
    obtain ⟨scalar, rfl, sk⟩ := typed ⟨rfl, rfl⟩ found read
    obtain ⟨_, _, _, _, _, _, _, repr, _⟩ := runs fuel (Nat.le_refl _)
    have eq : k = spec.sourceResultKind := by rw [(precise repr).1, sk, selectedKind spec]
    subst k
    rw [List.append_nil] at runs
    exact ⟨_, rfl, i, exp, fuel, runs⟩
  · rintro success id requested obj value ⟨eid, ek⟩ found read
    subst id requested
    have evaluation : ExecEvaluates impl (sourceCodeState ctx runtime locals (body kind))
        (ReturnedObservation runtime value) :=
      (body_iff (v := value) rfl).mpr ⟨obj, found, read, rfl⟩
    obtain ⟨_, _, _, _, fuel, runs⟩ := success _ value evaluation rfl
    obtain ⟨_, _, _, _, _, _, _, repr, _⟩ := runs fuel (Nat.le_refl _)
    rw [selectedKind spec] at repr
    exact kindOfPhysical repr

theorem success_iff (contract : ExternalSpec)
    (caches : ctx.cachedDeclarations = cachedDeclarationNames (program kind)) :
    P_success spec contract rejectExternals ↔
      ∀ facts remaining runtime locals initial w parameters,
        LCNFEntryCondition spec rejectExternals facts remaining runtime locals initial w parameters →
          Typed (single input kind) runtime locals := by
  constructor
  · intro success facts remaining rt env st w params entry
    exact (successfulEntry_iff spec entry).mpr
      (success (rejects contract) (finite spec.lowered) (addressSafe spec.lowered)
        caches facts remaining rt env st w params entry)
  · intro typed _ _ _ _ facts remaining rt env st w params entry
    exact (successfulEntry_iff spec entry).mp (typed facts remaining rt env st w params entry)

end FirBlueprint.Targets.UnifiedFragment.UnboxFrame.Entry
