import FirBlueprint.Targets.NatFragmentAgreement

/-! A source input test that decodes exactly the parameters actually read.
It does not execute the program and does not consult the target. -/

open FirBlueprint.Targets.UnifiedFragment
open private naturalValue? naturalValue?_iff from FirBlueprint.Targets.UnifiedExternalMeter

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

def select {α : Type} (code : LCNF.Code .impure) (id : FVarId) (x fallback : α) : α :=
  if id.name ∈ reads code then x else fallback

def input? (code : LCNF.Code .impure) (id : FVarId) (rt : RuntimeState) (v : Value) :=
  naturalValue? rt ``Nat.add (select code id v (.object (.tagged 0)))

def decode? (program : Fir.LeanIR.ImpureProgram) (entry : Name)
    (rt : RuntimeState) (u v : Value) : Option (Nat × Nat) := do
  let some decl := program.findDecl? entry | none
  let [x, y] := decl.params.toList | none
  let .code body := decl.value | none
  let a ← input? body x.fvarId rt u
  let b ← input? body y.fvarId rt v
  return (a, b)

variable {a b fuel : Nat} {u v : Value}

theorem EntryProfile.decode_iff (p : EntryProfile program entryName) :
    decode? program entryName rt u v = some (a, b) ↔
      NatArgument rt (select p.code p.left.fvarId u (.object (.tagged 0))) a ∧
      NatArgument rt (select p.code p.right.fvarId v (.object (.tagged 0))) b := by
  simp [decode?, p.findEntry, p.entryParams, p.entryCode, input?, Option.bind_eq_some_iff,
    naturalValue?_iff]

theorem EntryProfile.decode_some (p : EntryProfile program entryName) :
    (∃ pair, decode? program entryName rt u v = some pair) ↔ p.Accepts rt u v := by
  have one (id : FVarId) (x : Value) :
      (∃ n, NatArgument rt (select p.code id x (.object (.tagged 0))) n) ↔
      (id.name ∈ reads p.code → ∃ n, NatArgument rt x n) := by
    unfold select
    split
    · simp [*]
    · rename_i unused
      exact ⟨fun _ used => False.elim (unused used), fun _ => ⟨_, .tagged 0⟩⟩
  rw [Accepts, ← one, ← one]
  constructor
  · rintro ⟨⟨a, b⟩, got⟩
    obtain ⟨l, r⟩ := p.decode_iff.mp got
    exact ⟨⟨_, l⟩, ⟨_, r⟩⟩
  · rintro ⟨⟨a, l⟩, ⟨b, r⟩⟩
    exact ⟨(a, b), p.decode_iff.mpr ⟨l, r⟩⟩

theorem EntryProfile.transfer (p : EntryProfile program entryName) {final result}
    (evaluated : EvaluatesFormula program entryName rt
      (select p.code p.left.fvarId u (.object (.tagged 0)))
      (select p.code p.right.fvarId v (.object (.tagged 0))) a b final result) :
    EvaluatesFormula program entryName rt u v a b final result := by
  obtain ⟨arg, runs⟩ := evaluated
  have ok : Returns (ReturnedObservation final result)
      (initialState program entryName #[select p.code p.left.fvarId u (.object (.tagged 0)),
        select p.code p.right.fvarId v (.object (.tagged 0))] rt) :=
    ⟨run_done_sound _ _ _ _ ((runs _).1.mpr (Nat.le_refl _)), _, rfl⟩
  have same := p.sameEntry (u' := u) (v' := v) ok (fun h => ite_eq_left h) (fun h => ite_eq_left h)
  have back := p.sameEntry same.reached (u' := select p.code p.left.fvarId u (.object (.tagged 0)))
    (v' := select p.code p.right.fvarId v (.object (.tagged 0)))
    (fun h => (ite_eq_left h).symm) (fun h => (ite_eq_left h).symm)
  refine ⟨arg, fun n => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · exact fun h => (runs n).1.mp (back.run n h)
  · exact fun h => same.run n ((runs n).1.mpr h)
  · exact fun h => (runs n).2.mp (back.cost n _ h)
  · exact fun h => same.cost n _ ((runs n).2.mpr h)

theorem EntryProfile.computeDecoded (p : EntryProfile program entryName) (below : Below rt)
    (got : decode? program entryName rt u v = some (a, b)) :
    ∃ final result, EvaluatesFormula program entryName rt u v a b final result := by
  obtain ⟨l, r⟩ := p.decode_iff.mp got
  obtain ⟨final, result, eval⟩ := p.evaluatesFormula below l r
  exact ⟨_, _, p.transfer eval⟩

theorem EntryProfile.returns_iff (p : EntryProfile program entryName)
    (below : Below rt) (l : p.left.fvarId.name ∈ reads p.code → Earlier rt u)
    (r : p.right.fvarId.name ∈ reads p.code → Earlier rt v) :
    (∃ obs value, runProgram fuel validationExternals program entryName #[u, v] rt = .done obs ∧
      obs.outcome = .returned value) ↔
    neededFuel program entryName ≤ fuel ∧ (decode? program entryName rt u v).isSome := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨obs, value, done, returned⟩
    have ok : Returns obs (initialState program entryName #[u, v] rt) :=
      ⟨run_done_sound _ _ _ _ done, value, returned⟩
    obtain ⟨⟨a, b⟩, got⟩ := p.decode_some.mpr (p.needs ok l r)
    obtain ⟨_, _, _, runs⟩ := p.computeDecoded below got
    have eq := observationsEqual ok.1 (run_done_sound _ _ _ _ ((runs _).1.mpr (Nat.le_refl _)))
    rw [eq] at done
    exact ⟨(runs fuel).1.mp done, _, got⟩
  · rintro ⟨enough, ⟨a, b⟩, got⟩
    obtain ⟨_, value, _, runs⟩ := p.computeDecoded below got
    exact ⟨_, value, (runs fuel).1.mpr enough, rfl⟩

end FirBlueprint.Targets.NatFragment
