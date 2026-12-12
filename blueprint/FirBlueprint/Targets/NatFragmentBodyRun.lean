import FirBlueprint.Targets.NatFragmentEnvironment

/-! A successful body and its named call agree on the observation
and price. The named call spends one extra fuel unit on entry. -/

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

def Evaluates (p : EntryProfile program entryName) (rt : RuntimeState) (env : Env)
    (a b : Nat) (final : RuntimeState) (value : Value) : Prop :=
  EvaluatesFormula program entryName rt (left p env) (right p env) a b final value ∧
  ∀ fuel,
    (run fuel validationExternals (bodyState program rt env p.code) =
      .done (ReturnedObservation final value) ↔ advances p.code + 1 ≤ fuel) ∧
    (SourceMeter.measure validationExternals localCharge? fuel (bodyState program rt env p.code) =
      some (.done (ReturnedObservation final value), (formula program entryName).bytes a b) ↔
      advances p.code + 1 ≤ fuel)

theorem measuredEntry (p : EntryProfile program entryName) (u v : Value) (n : Nat) :
    measuredProgram (n + 1) program entryName #[u,v] rt =
      SourceMeter.measure validationExternals localCharge? n
        (bodyState program rt (Provider.inputs p u v) p.code) := by
  unfold measuredProgram
  rw [SourceMeter.measure, enteredBody p]
  have zero : localCharge? (initialState program entryName #[u,v] rt) = some 0 := rfl
  cases h : SourceMeter.measure validationExternals localCharge? n
    (bodyState program rt (Provider.inputs p u v) p.code) <;> simp [h, zero]

theorem evaluate (below : Below rt)
    (got : decode? program entryName rt (left p env) (right p env) = some (a,b)) :
    ∃ final value, Evaluates p rt env a b final value := by
  obtain ⟨final, value, eval⟩ := p.computeDecoded below got
  have bound := boundOfDecode got
  have ok : Returns (ReturnedObservation final value)
      (initialState program entryName #[left p env, right p env] rt) :=
    ⟨run_done_sound _ _ _ _ ((eval.2 _).1.mpr (Nat.le_refl _)), _, rfl⟩
  have transfer := p.sameOn p.sourceCode (ok.next (enteredBody p _ _ _))
    (other := env) (fun id member used => (bound.agree id member used).symm)
  have back := p.sameOn p.sourceCode transfer.reached bound.agree
  refine ⟨final, value, eval, fun n => ?_⟩
  have count : neededFuel program entryName = advances p.code + 2 := (Source.ofProfile p).fuel
  have raw := (eval.2 (n+1)).1
  unfold runProgram at raw
  rw [run, enteredBody p, count, Nat.succ_le_succ_iff] at raw
  have cost := (eval.2 (n+1)).2
  rw [measuredEntry p, count, Nat.succ_le_succ_iff] at cost
  exact ⟨⟨fun h => raw.mp (back.run n h), fun enough => transfer.run n (raw.mpr enough)⟩,
    ⟨fun h => cost.mp (back.cost n _ h), fun enough => transfer.cost n _ (cost.mpr enough)⟩⟩

def Prior (p : EntryProfile program entryName) (rt : RuntimeState) (env : Env) : Prop :=
  ∀ id : FVarId, id.name ∈ [p.left.fvarId.name, p.right.fvarId.name] → id.name ∈ reads p.code →
    ∀ v, lookup env id = some v → Earlier rt v

theorem recover (below : Below rt) (prior : Prior p rt env)
    (ok : Returns obs (bodyState program rt env p.code)) (returned : obs.outcome = .returned answer) :
    ∃ a b final, decode? program entryName rt (left p env) (right p env) = some (a,b) ∧
      obs = ReturnedObservation final answer ∧ Evaluates p rt env a b final answer := by
  have bound := boundOfReturn p ok
  have original := (p.sameOn p.sourceCode ok bound.agree).reached
  have named : Returns obs (initialState program entryName #[left p env, right p env] rt) :=
    ⟨prependStep (enteredBody p _ _ _) original.1, original.2⟩
  have accepted := p.needs named
    (fun h => prior _ (by simp) h _ (bound _ (by simp) h))
    (fun h => prior _ (by simp) h _ (bound _ (by simp) h))
  obtain ⟨⟨a,b⟩, got⟩ := p.decode_some.mpr accepted
  obtain ⟨final, value, eval⟩ := evaluate below got
  have eq := observationsEqual ok.1 (run_done_sound _ _ _ _ ((eval.2 _).1.mpr (Nat.le_refl _)))
  subst obs
  cases Outcome.returned.inj returned
  exact ⟨_, _, _, got, rfl, eval⟩

theorem returns_iff (below : Below rt) (prior : Prior p rt env) :
    (∃ obs value, run fuel validationExternals (bodyState program rt env p.code) = .done obs ∧
      obs.outcome = .returned value) ↔ advances p.code + 1 ≤ fuel ∧
        (decode? program entryName rt (left p env) (right p env)).isSome := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨obs, value, raw, returned⟩
    obtain ⟨_, _, _, got, rfl, eval⟩ := recover below prior
      ⟨run_done_sound _ _ _ _ raw, _, returned⟩ returned
    exact ⟨(eval.2 _).1.mp raw, _, got⟩
  · rintro ⟨enough, ⟨a,b⟩, got⟩
    obtain ⟨_, value, eval⟩ := evaluate below got
    exact ⟨_, value, (eval.2 _).1.mpr enough, rfl⟩

end Body

end FirBlueprint.Targets.NatFragment
