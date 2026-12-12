import FirBlueprint.Targets.NatFragmentRaw

/-! No caller-supplied natural meanings or charge derivation. A source
return on a related invocation determines the complete export behavior
at positive gas and the exact domain of target success at any gas. -/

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


variable {hosts : ResolvedHosts} {st : Wasm.Store Host} {w : RefinementWitness}
  {u v : Value} {x y : Wasm.Value} {a b fuel : Nat}

theorem RawOutcome.success {f : Formula} {cursor : Nat} {last value out}
    (valid : cursor ≤ wordModulus) (h : RawOutcome f a b cursor last value out) :
    (∃ values final, out = .Success values final) ↔ cursor + f.bytes a b ≤ wordModulus := by
  rw [← f.fits a b _ valid]
  unfold RawOutcome at h
  split at h
  · rename_i eq
    obtain ⟨_, _, ran, _⟩ := h
    simp [eq, ran]
  · rename_i _ _ eq
    obtain ⟨_, _, ran, _⟩ := h
    simp [eq, ran]

theorem SlotRel.earlier (repr : SlotRel w x u) (rel : ConcreteRuntimeRel st.host.runtime w rt) :
    Earlier rt u := by
  obtain ⟨_, _, rep⟩ := repr
  exact earlier_of_related rel.heap rep

def Correspondence (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (rt : RuntimeState) (u v : Value) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (st : Wasm.Store Host) (x y : Wasm.Value) : Prop :=
  (∀ fuel,
    (∃ obs value, runProgram fuel validationExternals program entry #[u, v] rt = .done obs ∧
      obs.outcome = .returned value) ↔
    neededFuel program entry ≤ fuel ∧ (decode? program entry rt u v).isSome) ∧
  ∀ fuel obs value, runProgram fuel validationExternals program entry #[u, v] rt = .done obs →
    obs.outcome = .returned value →
    ∃ a b final idx,
      decode? program entry rt u v = some (a, b) ∧ obs = ReturnedObservation final value ∧
      NatArgument final value ((formula program entry).answer.atPair a b) ∧
      measuredProgram fuel program entry #[u, v] rt =
        some (.done obs, (formula program entry).bytes a b) ∧
      target.wasmModule.findExport entry.toString = some idx ∧
      (∀ gas, RawOutcome (formula program entry) a b st.host.runtime.heap.heapCursor final value
        (Wasm.run (gas + 1) target.wasmModule idx st [y, x] hosts.env)) ∧
      ∀ gas, (∃ values last, Wasm.run gas target.wasmModule idx st [y, x] hosts.env =
        .Success values last) ↔
        0 < gas ∧ st.host.runtime.heap.heapCursor + (formula program entry).bytes a b ≤ wordModulus

theorem EntryProfile.correspondence (p : EntryProfile program entryName)
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (preservation : PreservesNamedExecution program entryName target hosts)
    (related : ConcreteRuntimeRel st.host.runtime w rt) (installed : st.host.externals = natAddProvider)
    (left : p.left.fvarId.name ∈ reads p.code → SlotRel w x u)
    (right : p.right.fvarId.name ∈ reads p.code → SlotRel w y v)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    Correspondence program entryName rt u v target hosts st x y := by
  have iff := fun fuel => p.returns_iff (fuel := fuel) related.heap.locationsBeforeNext
    (fun h => (left h).earlier related) (fun h => (right h).earlier related)
  refine ⟨iff, ?_⟩
  intro fuel obs result done returned
  obtain ⟨enough, decoded⟩ := (iff fuel).mp ⟨_, _, done, returned⟩
  obtain ⟨⟨a, b⟩, got⟩ := Option.isSome_iff_exists.mp decoded
  obtain ⟨final, value, idx, ⟨arg, runs⟩, found, outcomes⟩ :=
    p.rawExport lower adapt resolve preservation related installed left right valid got
  have eq := RunResult.done.inj (done.symm.trans ((runs fuel).1.mpr enough))
  subst obs
  cases Outcome.returned.inj returned
  refine ⟨_, _, _, _, got, rfl, arg, (runs fuel).2.mpr enough, found, outcomes, ?_⟩
  intro gas
  cases gas with
  | zero =>
    have zero := (p.oneFuel lower adapt found st [y, x] hosts.env 0).2
    exact iff_of_false (by rintro ⟨_, _, ran⟩; exact zero _ _ ran) (by simp)
  | succ gas => simpa using (outcomes gas).success valid.2

theorem natFragmentRaw (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    ∃ p : EntryProfile program entryName, ∃ sym target hosts,
      lowerSupported program = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      ∀ {rt : RuntimeState} {st : Wasm.Store Host} {w u v x y},
        ConcreteRuntimeRel st.host.runtime w rt → st.host.externals = natAddProvider →
        (p.left.fvarId.name ∈ reads p.code → SlotRel w x u) →
        (p.right.fvarId.name ∈ reads p.code → SlotRel w y v) →
        st.host.runtime.heap.AddressSpaceBudget 0 →
        Correspondence program entryName rt u v target hosts st x y := by
  obtain ⟨p⟩ := entryProfile source canonical
  obtain ⟨_, _, _, lower, valid, adapt, resolve, preservation⟩ :=
    natFragmentCompilerPreservation source canonical
  exact ⟨p, _, _, _, lower, valid, adapt, resolve,
    fun related installed left right enough =>
      p.correspondence lower adapt resolve preservation related installed left right enough⟩

end FirBlueprint.Targets.NatFragment
