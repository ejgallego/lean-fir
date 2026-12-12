import FirBlueprint.Targets.UnifiedNullary
import Fir.Wasm.Concrete.PersistenceCorrectness

/-! Characterizing both the observable effect and the full-runtime
incompatibility of cache publication on a cold named call. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.Nullary

private theorem markStrict {heap : Heap} {loc : Location} {cell : HeapCell}
    (found : findCell? heap loc = some cell) (live : cell.live = true)
    (ordinary : cell.persistent = false) (fuel : Nat) :
    ordinaryLiveCount (markPersistentLocationFuel (fuel + 1) heap loc) < ordinaryLiveCount heap := by
  obtain ⟨after, spec⟩ := Fir.LeanIR.Impure.replaceCell_spec_of_find heap loc cell
    { cell with rc := 0, persistent := true } found
  have parent := ordinaryLiveCount_replace_persistent found live ordinary spec.replaced
  rw [markPersistentLocationFuel]
  rw [found]
  have skip : (!cell.live || cell.persistent) = false := by simp [live, ordinary]
  simp only [skip, Bool.false_eq_true, ↓reduceIte, spec.replaced]
  refine Nat.lt_of_le_of_lt ?_ (show ordinaryLiveCount after < ordinaryLiveCount heap by omega)
  rw [← Array.foldl_toList]
  generalize cell.object.ownedValues.toList = xs
  clear spec parent
  induction xs generalizing after with
  | nil => exact Nat.le_refl _
  | cons v xs ih =>
    rw [List.foldl]
    refine Nat.le_trans (ih _) ?_
    cases v with
    | object ref =>
      cases ref with
      | heap child => exact ordinaryLiveCount_markPersistentLocationFuel_le _ _ _
      | tagged => exact Nat.le_refl _
    | _ => exact Nat.le_refl _

/-- Publishing changes the observation exactly for a live result object
which was still ordinary. No acyclicity or disjointness is assumed. -/
theorem observation_changes_iff (runtime : RuntimeState) (entry : Name) (value : Value) :
    ReturnedObservation (runtime.setGlobal entry value) value ≠ ReturnedObservation runtime value ↔
      ∃ loc cell, value = .object (.heap loc) ∧ findCell? runtime.heap loc = some cell ∧
        cell.live = true ∧ cell.persistent = false := by
  rw [Ne, observation_iff]
  cases value with
  | object ref =>
    cases ref with
    | tagged => simp [RuntimeState.markPersistent]
    | heap loc =>
      change markPersistentLocationFuel _ runtime.heap loc ≠ runtime.heap ↔ _
      cases found : findCell? runtime.heap loc with
      | none => simp [markPersistentLocationFuel, found]
      | some cell =>
        by_cases live : cell.live
        · by_cases persistent : cell.persistent
          · simp [markPersistentLocationFuel, found, persistent]
          · have ordinary := Bool.eq_false_iff.mpr persistent
            refine ⟨fun _ => ⟨loc, cell, rfl, found, live, ordinary⟩, fun _ same => ?_⟩
            have lt := markStrict found live ordinary runtime.heap.length
            rw [same] at lt
            exact Nat.lt_irrefl _ lt
        · simp [markPersistentLocationFuel, found, live]
  | _ => simp [RuntimeState.markPersistent]

/-- A cold named invocation yields precisely the runtime obtained by
publishing the returned value. The export executes the body with its
usual postcondition and cannot refine that published source runtime. -/
theorem coldExport {program : ImpureProgram} {entry : Name} {decl body resultKind}
    (source : UnifiedProgram program entry) (found : program.findDecl? entry = some decl)
    (code : decl.value = .code body) (empty : decl.params = #[])
    (result : effectiveDeclarationResultKind? decl = some resultKind) :
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime initial w bytes fuel obs value},
        ExecutionState unifiedProvider runtime initial w bytes →
        findGlobal? runtime.globals entry = none →
        measuredProgram fuel program entry #[] runtime = some (.done obs, bytes) →
        obs.outcome = .returned value →
        ∃ final, UnifiedExecutionBudget program [] runtime [] body final (.returned value) bytes ∧
          obs = ReturnedObservation (final.setGlobal entry value) value ∧
          (∃ n env joins, ExecSteps validationExternals n (initialState program entry #[] runtime)
            { program, runtime := final.setGlobal entry value, env, joins, control := .yielded value }) ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial []
            (RefinedReturnPost final value resultKind []) ∧
          ¬ ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial []
            (RefinedReturnPost (final.setGlobal entry value) value resultKind []) := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, validated, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly source
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial w bytes fuel obs value state miss metered returned
  obtain ⟨_, final, execution, same⟩ := (miss_iff source found code empty miss returned).mp metered
  have bound : bindParams decl.params #[] = .ok [] := by rw [empty]; rfl
  have params : declarationParameterKinds? program decl = some #[] := by
    simp [declarationParameterKinds?, empty]
  obtain ⟨index, exported, limit, runs⟩ :=
    unifiedCompilerPreservation source lowered adapted resolved state.clear state.installed
      state.related state.objects state.tables state.budget found code bound params .nil result execution
  obtain ⟨_, _, _, path⟩ := missSteps source found code empty miss execution (.inl state.charge_lt)
  refine ⟨final, execution, same, ⟨_, _, _, path.execSteps⟩, ⟨index, exported, limit, runs⟩, ?_⟩
  rintro ⟨other, selected, threshold, also⟩
  obtain rfl := Option.some.inj (selected.symm.trans exported)
  obtain ⟨vs, store, ran, post⟩ := runs (limit + threshold) (by omega)
  obtain ⟨out, after, again, w', _, related, _⟩ := also (limit + threshold) (by omega)
  cases ran.symm.trans again
  exact execution.excludesPublication miss post ⟨w', related⟩

end FirBlueprint.Targets.UnifiedFragment.Nullary
